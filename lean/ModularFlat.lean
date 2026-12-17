import ModularGrid
import ModularSpace
import ModularLine

/-! The flat diagonal law on a line follows from the wire distances.
In higher dimensions the space and its diagonal law are separate
geometric inputs to the reduction of v0.8.12. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Finset Filter

variable {ι E : Type} [Fintype ι] [DecidableEq ι] {s : Finset ι}

omit [Fintype ι] in
private theorem span_eq (D : Finset ι → ℝ) (mono : Monotone D)
    (single : ∀ i, D {i} = 0)
    (attach : ∀ (t : Finset ι) (i : ι), i ∈ t → ∀ j, D (insert j t) ≤ D t + D {i,j})
    (hs : s.Nonempty) (x : ι → ℝ)
    (pair : ∀ i ∈ s, ∀ j ∈ s, D {i,j} = |x i - x j|) :
    D s = s.sup' hs x - s.inf' hs x := by
  refine le_antisymm ?_ ?_
  · simpa using ModularPoint.range_bound D single attach hs x (ε := 0)
      (fun i hi j hj => by rw [pair i hi j hj,add_zero])
  obtain ⟨a,ha,top⟩ := exists_mem_eq_sup' hs x
  obtain ⟨b,hb,bot⟩ := exists_mem_eq_inf' hs x
  rw [top,bot]
  exact (le_abs_self _).trans ((pair a ha b hb).symm.trans_le
    (mono (insert_subset ha (singleton_subset_iff.mpr hb))))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Only the indicated support has to lie on a line. -/
theorem ModularSpace.collinear (S : ModularSpace E) (p : ι → E) (hs : s.Nonempty)
    (x : ι → ℝ) (line : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) = |x i - x j|) :
    S.widthAt p s = hilbertWidth s hs p := by
  obtain ⟨W,cuts,pairs⟩ := hilbert_cuts p
  have attach (t : Finset ι) (i : ι) (hi : i ∈ t) (j : ι) :
      width W.w (insert j t) ≤ width W.w t + width W.w {i,j} := by
    apply le_trans _ (width_union_le W.w W.nn (s := t) (t := {i,j}) ⟨i,by simp [hi]⟩)
    exact width_mono W.w W.nn (insert_subset (by simp) subset_union_left)
  rw [← cuts,span_eq _ (width_mono W.w W.nn) (width_singleton W.w) attach hs x
    (fun i hi j hj => (pairs i j).trans (line i hi j hj))]
  have repr : ∃ D : Finset ι → ℝ, S.widthAt p = D ∧ Monotone D ∧
      (∀ i, D {i} = 0) ∧
      (∀ (t : Finset ι) (i : ι), i ∈ t → ∀ j, D (insert j t) ≤ D t + D {i,j}) := by
    by_cases active : ∃ i j, p i ≠ p j
    · obtain ⟨P,a,ha,eval⟩ := S.chart p active
      refine ⟨fun t => a * P.price t,?_,fun _ _ h =>
        mul_le_mul_of_nonneg_left (P.price_mono h) ha.le,fun i => ?_,fun t i hi j => ?_⟩
      · funext t
        rw [widthAt,eval,Real.log_rpow (zero_lt_one.trans_le (P.one_le_diag _)),
          ModularPoint.price,mul_div_assoc]
      · change a * P.price {i} = 0
        rw [P.price_small (s := {i}) (by simp),mul_zero]
      · rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (P.insert_le hi j) ha.le
    push_neg at active
    refine ⟨fun _ => 0,?_,fun _ _ _ => le_rfl,fun _ => rfl,fun _ _ _ _ => by simp⟩
    funext t
    rw [widthAt,S.constant p active _ (ModularPoint.diag_ne_zero t),Real.log_one,zero_div]
  obtain ⟨D,eq,m,z,att⟩ := repr
  rw [eq]
  apply span_eq D m z att hs x
  intro i hi j hj
  rw [← eq,S.width_pair,line i hi j hj]

def ModularSpace.DiagonalLaw (S : ModularSpace E) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (p : A → E) (t : Finset A) (ht : t.Nonempty),
    S.widthAt p t = hilbertWidth t ht p

theorem ModularSpace.line_law (S : ModularSpace ℝ) : S.DiagonalLaw :=
  fun p _ ht => S.collinear p ht p (fun _ _ _ _ => Real.dist_eq _ _)

theorem gridPoint_of_flat (m : ℕ) (S : ModularSpace (EuclideanSpace ℝ (Fin (m+1))))
    (law : S.DiagonalLaw) : GridPoint m := by
  obtain ⟨i,j,ne⟩ := exists_pair_ne (GridSite m)
  obtain ⟨_,P,h⟩ := S.normalized (gridPlacement m) ⟨i,j,(grid_injective m).ne ne⟩
  refine ⟨P,fun a => ?_⟩
  rw [h,law _ _ (fullMenu_nonempty _ a),law _ _ univ_nonempty]
  rfl

theorem universalRate_of_flats
    (flats : ∃ᶠ m : ℕ in atTop, ∃ S : ModularSpace (EuclideanSpace ℝ (Fin (m+1))),
      S.DiagonalLaw) : UniversalRate :=
  universalRate_of_gridPoints (flats.mono fun m ⟨S,law⟩ => gridPoint_of_flat m S law)

/-- A single flattening cannot calibrate even the pairs of three
distinct sites. In particular the two-endpoint model cannot be used
as a higher-dimensional flat. -/
theorem no_single_cut [Nontrivial ι] (large : 2 < Fintype.card ι)
    (p : ι → E) (hp : Function.Injective p) (L : Finset ι) (h : Cross L univ) :
    ¬ ∀ a, (cutPoint L h).price (fullMenu ι a) =
        menuWidth p a / hilbertWidth univ univ_nonempty p := by
  intro law
  let f (i : ι) := decide (i ∈ L)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    let a : MenuLabel ι := ⟨{i,j},one_lt_card.mpr ⟨i,by simp,j,by simp,ne⟩⟩
    have pos : 0 < (cutPoint L h).wire i j :=
      (div_pos (menuWidth_pos hp a) (menuWidth_pos hp (fullLabel ι))).trans_eq (law a).symm
    rw [← ModularPoint.place_dist,cutPoint_dist] at pos
    by_cases hi : i ∈ L <;> by_cases hj : j ∈ L <;> simp [f,hi,hj] at eq pos
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_bool] at bound
  exact not_le_of_gt large bound

#print axioms no_single_cut
#print axioms ModularSpace.collinear
#print axioms ModularSpace.line_law
#print axioms gridPoint_of_flat
#print axioms universalRate_of_flats
end ATG.Geo
