import GeoRanges

/-! Any two nonempty supports admit a line representation of their
prescribed widths. The construction does not have to preserve the
widths of any other supports. -/
namespace ATG.Geo
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem range_eq {s : Finset ι} {a : ι} {z : ι → ℝ} {r : ℝ}
    (ha : a ∈ s) (zero : z a = 0) (nn : ∀ i, 0 ≤ z i)
    (hi : ∀ i ∈ s, z i ≤ r) (top : 0 < r → ∃ i ∈ s, z i = r) :
    width (line z).w s = r := by
  have hs : s.Nonempty := ⟨a,ha⟩
  have lo : s.inf' hs z = 0 :=
    le_antisymm ((inf'_le z ha).trans_eq zero) (le_inf' _ _ fun i _ => nn i)
  rw [line_width z s hs,lo,sub_zero]
  refine le_antisymm (sup'_le _ _ hi) ?_
  rcases le_or_gt r 0 with h|h
  · exact h.trans ((nn a).trans (le_sup' z ha))
  obtain ⟨i,hi,eq⟩ := top h
  exact eq.symm.trans_le (le_sup' z hi)

private theorem ordered_ranges (P : Cuts ι) (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) (ord : width P.w A ≤ width P.w B) :
    ∃ z : ι → ℝ, width (line z).w A = width P.w A ∧
      width (line z).w B = width P.w B ∧ width (line z).w univ ≤ width P.w univ := by
  -- Use a common zero whenever the two sets meet.
  obtain ⟨a,b,ha,hb,tie⟩ : ∃ a b, a ∈ A ∧ b ∈ B ∧
      (a = b ∨ ∀ i ∈ B, i ∉ A) := by
    by_cases common : ∃ i ∈ B, i ∈ A
    · obtain ⟨i,hi,hi'⟩ := common
      exact ⟨i,i,hi',hi,Or.inl rfl⟩
    · push_neg at common
      exact ⟨_,_,hA.choose_spec,hB.choose_spec,Or.inr common⟩
  let z (i : ι) := if i = a ∨ i = b then 0 else if i ∈ A then width P.w A else width P.w B
  have za : z a = 0 := by simp [z]
  have zb : z b = 0 := by simp [z]
  have nn (i : ι) : 0 ≤ z i := by
    unfold z
    split
    · exact le_rfl
    · split <;> exact width_nonneg P.w P.nn _
  have cap (i : ι) : z i ≤ width P.w B := by
    unfold z
    split
    · exact width_nonneg P.w P.nn _
    · split <;> first | exact ord | exact le_rfl
  have other (s : Finset ι) (r : ι) (hr : 0 < width P.w s) : ∃ i ∈ s, i ≠ r := by
    by_contra! one
    have sub : s ⊆ {r} := fun i hi => mem_singleton.mpr (one i hi)
    exact (not_le.mpr hr) ((width_mono P.w P.nn sub).trans_eq (width_singleton _ _))
  refine ⟨z,range_eq ha za nn ?_ ?_,range_eq hb zb nn (fun i _ => cap i) ?_,?_⟩
  · intro i hi
    simp only [z,if_pos hi]
    split
    · exact width_nonneg P.w P.nn _
    · exact le_rfl
  · intro pos
    obtain ⟨i,hi,ne⟩ := other A a pos
    have ne' : i ≠ b := by
      rcases tie with eq|disj
      · exact eq ▸ ne
      · exact fun h => disj b hb (h ▸ hi)
    exact ⟨i,hi,by simp [z,hi,ne,ne']⟩
  · intro pos
    obtain ⟨i,hi,ne,top⟩ : ∃ i ∈ B, i ≠ b ∧ (i ∈ A → width P.w A = width P.w B) := by
      by_cases sub : B ⊆ A
      · obtain ⟨i,hi,ne⟩ := other B b pos
        exact ⟨i,hi,ne,fun _ => le_antisymm ord (width_mono P.w P.nn sub)⟩
      · rcases tie with eq|disj
        · obtain ⟨i,hi,out⟩ := not_subset.mp sub
          exact ⟨i,hi,fun h => out ((h.trans eq.symm).symm ▸ ha),fun h => (out h).elim⟩
        · obtain ⟨i,hi,ne⟩ := other B b pos
          exact ⟨i,hi,ne,fun h => (disj i hi h).elim⟩
    have ne' : i ≠ a := by
      rcases tie with eq|disj
      · exact fun h => ne (h.trans eq)
      · exact fun h => disj i hi (h.symm ▸ ha)
    refine ⟨i,hi,?_⟩
    simp only [z,ne,ne',or_self,if_false]
    split
    · exact top ‹_›
    · exact rfl
  · have hu : (univ : Finset ι).Nonempty := ⟨a,mem_univ _⟩
    rw [line_width z univ hu]
    exact (sub_le_self _ (le_inf' _ _ fun i _ => nn i)).trans
      ((sup'_le _ _ (fun i _ => cap i)).trans (width_mono P.w P.nn (subset_univ B)))

theorem two_ranges (P : Cuts ι) (S : Bool → Finset ι) (hs : ∀ i, (S i).Nonempty) :
    ∃ z : ι → ℝ, (∀ i, width (line z).w (S i) = width P.w (S i)) ∧
      width (line z).w univ ≤ width P.w univ := by
  rcases le_total (width P.w (S false)) (width P.w (S true)) with h|h
  · obtain ⟨z,hf,ht,le⟩ := ordered_ranges P _ _ (hs false) (hs true) h
    exact ⟨z,Bool.forall_bool.mpr ⟨hf,ht⟩,le⟩
  · obtain ⟨z,ht,hf,le⟩ := ordered_ranges P _ _ (hs true) (hs false) h
    exact ⟨z,Bool.forall_bool.mpr ⟨hf,ht⟩,le⟩

/-- Two supports can overlap, be nested or coincide. Their widths
are computed in the same nonnegative cut system. -/
theorem two_target [Nonempty ι] (P : Cuts ι) (S : Bool → Finset ι)
    (hs : ∀ i, (S i).Nonempty) (hp : 0 < width P.w univ) : P.TargetTest S := by
  obtain ⟨z,same,le⟩ := two_ranges P S hs
  exact target_of_ranges P S hs hp z same le

#print axioms two_ranges
#print axioms two_target
end ATG.Geo
