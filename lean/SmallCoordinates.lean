import SliceProjector

/-! Choose coordinate directions whose images form a basis of the
quotient. Differences supported on these coordinates cannot lie in
the subspace unless they vanish. -/
namespace ATG.Slices
open Finset Module Submodule

theorem independent_cube {D : Type} [Fintype D] (W : Submodule ℝ (D → ℝ)) :
    ∃ s : Finset D, s.card = finrank ℝ ((D → ℝ) ⧸ W) ∧
      ∀ x : D → ℝ, x ∈ W → (∀ i, i ∉ s → x i = 0) → x = 0 := by
  classical
  let e := Pi.basisFun ℝ D
  let v := W.mkQ ∘ e
  obtain ⟨κ,a,inj,sp,li⟩ := exists_linearIndependent' ℝ v
  letI := Fintype.ofInjective a inj
  have full : span ℝ (Set.range (v ∘ a)) = ⊤ := by
    rw [sp]
    unfold v
    rw [Set.range_comp, ← map_span, e.span_eq, Submodule.map_top, range_mkQ]
  let s := univ.image a
  refine ⟨s,?_,?_⟩
  · rw [finrank_eq_card_basis (Basis.mk li full.ge)]
    exact (card_image_of_injective univ inj).trans card_univ
  intro x hx hs
  have expand : (∑ i, x i • e i) = x := by
    simpa [e] using e.sum_repr x
  have vanish : (∑ j, x (a j) • (v ∘ a) j) = 0 := by
    calc
      _ = ∑ i ∈ s, x i • v i := (sum_image inj.injOn).symm
      _ = ∑ i, x i • v i := sum_subset (subset_univ s)
        fun i _ hi => by rw [hs i hi, zero_smul]
      _ = W.mkQ x := by
        simpa only [map_sum, map_smul] using congrArg W.mkQ expand
      _ = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hx
  have h := Fintype.linearIndependent_iff.mp li (fun j => x (a j)) vanish
  funext i
  by_cases hi : i ∈ s
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h j
  · exact hs i hi

#print axioms independent_cube
end ATG.Slices
