import SliceProjector

/-! A projection with prescribed kernel. Its trace counts the directions
lost when restricting one axis to the span of the integer annihilators. -/
namespace ATG.Slices
open Module Finset
open scoped InnerProductSpace

variable {D : Type} [Fintype D]

theorem complement_projector (W : Submodule ℝ (D → ℝ)) :
    ∃ P : Matrix D D ℝ, (∀ a b, P a b = P b a) ∧
      (∀ a b, (∑ c, P a c * P c b) = P a b) ∧
      (∑ a, P a a) = (finrank ℝ ((D → ℝ) ⧸ W) : ℝ) ∧
      (∀ x : D → ℝ, (∀ a, (∑ c, P a c * x c) = 0) ↔ x ∈ W) := by
  classical
  let e : (D → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ D := (WithLp.linearEquiv 2 ℝ (D → ℝ)).symm
  let U := (W.map e.toLinearMap)ᗮ
  let b := stdOrthonormalBasis ℝ U
  let P : Matrix D D ℝ := Matrix.of fun a d => ∑ i, (b i).val a * (b i).val d
  have action (x : EuclideanSpace ℝ D) (a : D) :
      (∑ c, P a c * x c) = (U.orthogonalProjection x).val a := by
    let coord : U →ₗ[ℝ] ℝ :=
      { toFun := fun u => u.val a
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    change _ = coord (U.orthogonalProjection x)
    rw [b.orthogonalProjection_eq_sum, map_sum]
    simp only [P, Matrix.of_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, sum_mul, coord, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact sum_congr rfl fun _ _ => by ring
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro a d
    simp only [P, Matrix.of_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · intro a d
    have fixes (x : U) : (∑ c, P a c * x.val c) = x.val a := by
      rw [action, U.orthogonalProjection_mem_subspace_eq_self]
    have col (c) : P c d = ∑ i, (b i).val c * (b i).val d := rfl
    simp only [col, mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul, fixes]
  · have unit (i) : (∑ a, (b i).val a * (b i).val a) = 1 := by
      have eq : ⟪(b i).val, (b i).val⟫_ℝ = ∑ a, (b i).val a * (b i).val a := by
        simp [PiLp.inner_apply, RCLike.inner_apply]
      rw [← eq, real_inner_self_eq_norm_sq]
      exact (congrArg (fun r : ℝ => r ^ 2) (b.orthonormal.norm_eq_one i)).trans (one_pow _)
    have dim : finrank ℝ U = finrank ℝ ((D → ℝ) ⧸ W) := by
      have h := (W.map e.toLinearMap).finrank_add_finrank_orthogonal
      rw [e.finrank_map_eq, ← e.finrank_eq, add_comm] at h
      exact add_right_cancel (h.trans W.finrank_quotient_add_finrank.symm)
    simp only [P, Matrix.of_apply]
    rw [sum_comm]
    simp only [unit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, dim]
  · intro x
    have eq : (∀ a, (∑ c, P a c * x c) = 0) ↔ U.orthogonalProjection (e x) = 0 := by
      constructor
      · intro h
        apply Subtype.ext
        apply e.symm.injective
        funext a
        exact (action (e x) a).symm.trans (h a)
      · intro h a
        exact (action (e x) a).trans (by rw [h]; rfl)
    rw [eq, Submodule.orthogonalProjection_eq_zero_iff]
    unfold U
    rw [Submodule.orthogonal_orthogonal, W.mem_map_equiv, e.symm_apply_apply]

theorem complement_row [DecidableEq D] {P : Matrix D D ℝ} {W : Submodule ℝ (D → ℝ)}
    (symm : ∀ a b, P a b = P b a)
    (idem : ∀ a b, (∑ c, P a c * P c b) = P a b)
    (ker : ∀ x : D → ℝ, (∀ a, (∑ c, P a c * x c) = 0) ↔ x ∈ W)
    (a : D) : (fun b => (if a = b then 1 else 0) - P a b) ∈ W := by
  apply (ker _).mp
  intro d
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    if_true, symm a, idem, sub_self]

#print axioms complement_projector
#print axioms complement_row
end ATG.Slices
