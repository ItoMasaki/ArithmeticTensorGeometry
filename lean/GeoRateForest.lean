import GeoRanges
import GeoBudgetBridge

/-! A rooted forest of pair supports can be priced on a line whenever
an edge longer than half the total width never increases the length of
its preceding edge. Edges out of roots have no predecessor. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Finset
open scoped Classical

variable {ι I : Type} {u v : I → ι} {w : I → ℝ} {δ : ℝ}

/-- Every nonroot has a unique incoming edge. A strictly increasing
level rules out cycles. Place each child at the prescribed distance
to the left if possible and to the right otherwise. -/
theorem forest_potential (level : ι → ℕ) (child : Function.Injective v)
    (rise : ∀ i, level (u i) < level (v i)) (hδ : 0 ≤ δ)
    (hw : ∀ i, 0 ≤ w i) (cap : ∀ i, w i ≤ δ)
    (step : ∀ i j, v j = u i → 2 * w i ≤ δ ∨ w i ≤ w j) :
    ∃ z : ι → ℝ, (∀ a, 0 ≤ z a ∧ z a ≤ δ) ∧ ∀ i, |z (u i) - z (v i)| = w i := by
  let move (p d : ℝ) := if d ≤ p then p-d else p+d
  have place (p d : ℝ) (hp : 0 ≤ p ∧ p ≤ δ) (hd : 0 ≤ d)
      (room : d ≤ p ∨ d ≤ δ-p) :
      (0 ≤ move p d ∧ move p d ≤ δ) ∧ |p - move p d| = d := by
    unfold move
    split
    · rename_i fit
      rw [sub_sub_cancel,abs_of_nonneg hd]
      exact ⟨⟨sub_nonneg.mpr fit,(sub_le_self p hd).trans hp.2⟩,rfl⟩
    · rename_i out
      rw [sub_add_cancel_left,abs_neg,abs_of_nonneg hd]
      exact ⟨⟨add_nonneg hp.1 hd,by linarith only [room.resolve_left out]⟩,rfl⟩
  have prior (a : ι) (h : ∃ i, v i = a) : level (u h.choose) < level a := by
    exact (rise h.choose).trans_eq (congrArg level h.choose_spec)
  let next (a : ι) (prev : ∀ b, level b < level a → ℝ) :=
    if h : ∃ i, v i = a then move (prev (u h.choose) (prior a h)) (w h.choose) else 0
  let y : ι → ℝ := (measure level).wf.fix (C := fun _ => ℝ) next
  have drawEq (a) : y a = if h : ∃ i, v i = a then
      move (y (u h.choose)) (w h.choose) else 0 :=
    WellFounded.fix_eq (C := fun _ => ℝ) (measure level).wf next a
  have draw (i : I) : y (v i) = move (y (u i)) (w i) := by
    have h : ∃ j, v j = v i := ⟨i,rfl⟩
    rw [drawEq (v i),dif_pos h,child h.choose_spec]
  have at_root (a : ι) (h : ¬ ∃ i, v i = a) : y a = 0 := by rw [drawEq,dif_neg h]
  have length (i : I) : |y (u i) - y (v i)| = w i := by
    rw [draw]
    unfold move
    split <;> simp [hw i,abs_of_nonneg]
  refine ⟨y,?_,length⟩
  intro a
  induction a using (measure level).wf.induction with
  | h a ih =>
    by_cases h : ∃ i, v i = a
    · obtain ⟨i,rfl⟩ := h
      have prev : 0 ≤ y (u i) ∧ y (u i) ≤ δ := ih (u i) (rise i)
      rw [draw]
      refine (place _ _ prev (hw i) ?_).1
      by_cases pred : ∃ j, v j = u i
      · obtain ⟨j,edge⟩ := pred
        rcases step i j edge with short|smaller
        · rcases le_total (w i) (y (u i)) with fit|fit
          · exact .inl fit
          · exact .inr (by linarith only [short,fit])
        have earlier : 0 ≤ y (u j) ∧ y (u j) ≤ δ :=
          ih (u j) (lt_trans (rise j) (by rw [edge]; exact rise i))
        have dist := length j
        rw [edge] at dist
        rcases le_total (y (u i)) (y (u j)) with sign|sign
        · rw [abs_of_nonneg (sub_nonneg.mpr sign)] at dist
          exact .inr (by linarith only [earlier.2,dist,smaller])
        · rw [abs_of_nonpos (sub_nonpos.mpr sign)] at dist
          exact .inl (by linarith only [earlier.1,dist,smaller])
      · right
        rw [at_root _ pred,sub_zero]
        exact cap i
    · rw [at_root _ h]
      exact ⟨le_rfl,hδ⟩

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [Nonempty I] [DecidableEq I]

/-- Color the sites so each support sees the two endpoints of a forest edge.
Its cost uses the full original support width, regardless of support size. -/
theorem forest_support_target {A : Type} [DecidableEq A] {parent node : I → A}
    (P : Cuts ι) (hp : 0 < width P.w univ) (S : I → Finset ι)
    (color : ι → A) (edges : ∀ i, (S i).image color = {parent i,node i})
    (level : A → ℕ) (child : Function.Injective node)
    (rise : ∀ i, level (parent i) < level (node i))
    (step : ∀ i j, node j = parent i →
      2 * width P.w (S i) ≤ width P.w univ ∨ width P.w (S i) ≤ width P.w (S j)) :
    P.TargetTest S := by
  obtain ⟨z,bd,eq⟩ := forest_potential (w := fun i => width P.w (S i))
    level child rise hp.le (fun i => width_nonneg _ P.nn _)
    (fun i => width_mono _ P.nn (subset_univ _)) step
  have ne (i) : ((S i).image color).Nonempty := by rw [edges]; simp
  apply target_of_ranges _ _ (fun i => (ne i).of_image) hp (z ∘ color)
  · intro i
    rw [line_width _ _ (ne i).of_image,← sup'_image (ne i),← inf'_image (ne i)]
    generalize_proofs h
    revert h
    rw [edges]
    intro
    rw [range_pair,eq]
  · rw [line_width _ _ univ_nonempty]
    exact (sub_le_self _ (le_inf' _ _ (fun a _ => (bd (color a)).1))).trans
      (sup'_le _ _ (fun a _ => (bd (color a)).2))

/-- The exact log-sum comparison for varying edge lengths.
No restrictions on the pattern of positive cut masses are required. -/
theorem forest_target (P : Cuts ι) (hp : 0 < width P.w univ)
    (level : ι → ℕ) (child : Function.Injective v)
    (rise : ∀ i, level (u i) < level (v i))
    (step : ∀ i j, v j = u i →
      2 * width P.w {u i,v i} ≤ width P.w univ ∨
        width P.w {u i,v i} ≤ width P.w {u j,v j}) :
    P.TargetTest (fun i => {u i,v i}) :=
  forest_support_target P hp _ id (fun _ => image_id) level child rise step

/-- In any real inner product space, only the edge lengths and the
total width enter the condition. Root edges have unrestricted lengths. -/
theorem hilbert_forest_rate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (level : ι → ℕ) (child : Function.Injective v)
    (rise : ∀ i, level (u i) < level (v i))
    (hw : ∀ i, 0 < dist (p (u i)) (p (v i)))
    (step : ∀ i j, v j = u i →
      2 * dist (p (u i)) (p (v i)) ≤ hilbertWidth univ univ_nonempty p ∨
        dist (p (u i)) (p (v i)) ≤ dist (p (u j)) (p (v j))) :
    PeakRateTest (fun i => {u i,v i}) (fun i => dist (p (u i)) (p (v i)))
      (hilbertWidth univ univ_nonempty p) := by
  obtain ⟨P,total,pair⟩ := hilbert_cuts p
  simp only [← total univ univ_nonempty,← pair] at hw step ⊢
  obtain ⟨i⟩ := ‹Nonempty I›
  have hp := (hw i).trans_le (width_mono _ P.nn (subset_univ _))
  exact ((forest_target P hp level child rise step).budget hw hp).rate hw hp

/-- Choose one site of each support that no other support reads. Give it
its own leaf color and give all other sites the common root color. The
supports may overlap arbitrarily away from the chosen sites. -/
theorem private_site_target (P : Cuts ι) (hp : 0 < width P.w univ)
    (S : I → Finset ι) (large : ∀ i, 1 < (S i).card)
    (own : ∀ i, ∃ a ∈ S i, ∀ j, a ∈ S j → j = i) : P.TargetTest S := by
  choose site mem only using own
  let color (a : ι) : Option I := if h : ∃ i, site i = a then some h.choose else none
  have edges (i) : (S i).image color = {none,some i} := by
    have chosen (a) (ha : a ∈ S i) (h : ∃ j, site j = a) : h.choose = i :=
      (only h.choose i (h.choose_spec.symm ▸ ha)).symm
    refine Subset.antisymm (fun a ha => ?_) ?_
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      unfold color
      split
      · rename_i h
        simp [chosen _ hb h]
      · simp
    apply insert_subset
    · obtain ⟨b,hb,ne⟩ : ∃ b ∈ S i, b ≠ site i := by
        obtain ⟨c,hc,d,hd,diff⟩ := one_lt_card.mp (large i)
        by_cases h : c = site i
        · exact ⟨d,hd,fun e => diff (h.trans e.symm)⟩
        · exact ⟨c,hc,h⟩
      have free : ¬ ∃ j, site j = b := by
        intro h
        exact ne (h.choose_spec.symm.trans (congrArg site (chosen b hb h)))
      exact mem_image.mpr ⟨b,hb,dif_neg free⟩
    · have h : ∃ j, site j = site i := ⟨i,rfl⟩
      refine singleton_subset_iff.mpr (mem_image.mpr ⟨site i,mem i,?_⟩)
      unfold color
      rw [dif_pos h,chosen _ (mem i) h]
  exact forest_support_target (parent := fun _ => none) (node := some) P hp S color
    edges (fun a => if a.isSome then 1 else 0) (fun _ _ e => Option.some.inj e) (fun _ => by simp)
      (fun _ _ h => by contradiction)

/-- Disjoint supports of arbitrary cardinalities and unequal widths. -/
theorem disjoint_support_target (P : Cuts ι) (hp : 0 < width P.w univ)
    (S : I → Finset ι) (large : ∀ i, 1 < (S i).card)
    (disj : Pairwise (fun i j => Disjoint (S i) (S j))) : P.TargetTest S := by
  apply private_site_target P hp S large
  intro i
  obtain ⟨a,ha,_⟩ := one_lt_card.mp (large i)
  exact ⟨a,ha,fun j hj => of_not_not fun ne => disjoint_left.mp (disj ne) hj ha⟩

theorem hilbert_private_site_rate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (hw : ∀ i, 0 < hilbertWidth (S i) (hs i) p)
    (large : ∀ i, 1 < (S i).card) (own : ∀ i, ∃ a ∈ S i, ∀ j, a ∈ S j → j = i) :
    PeakRateTest S (fun i => hilbertWidth (S i) (hs i) p)
      (hilbertWidth univ univ_nonempty p) := by
  obtain ⟨P,total,_⟩ := hilbert_cuts p
  simp only [← total] at hw ⊢
  obtain ⟨i⟩ := ‹Nonempty I›
  have hp := (hw i).trans_le (width_mono _ P.nn (subset_univ _))
  exact ((private_site_target P hp S large own).budget hw hp).rate hw hp

#print axioms forest_potential
#print axioms forest_support_target
#print axioms forest_target
#print axioms hilbert_forest_rate
#print axioms private_site_target
#print axioms disjoint_support_target
#print axioms hilbert_private_site_rate
end ATG.Geo
