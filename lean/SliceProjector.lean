import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Projection onto the span of the one-variable factors of a slice family. -/
namespace ATG.Slices
open Module Finset
open scoped InnerProductSpace

variable {D J : Type} [Fintype D] [Fintype J]

/-- A family of real vectors is fixed by a symmetric idempotent whose trace
is at most the size of the family. The vectors need not be independent. -/
theorem projector (f : J → D → ℝ) :
    ∃ P : Matrix D D ℝ, (∀ a b, P a b = P b a) ∧
      (∀ a b, (∑ c, P a c * P c b) = P a b) ∧
      (∀ j a, (∑ c, P a c * f j c) = f j a) ∧
      (∑ a, P a a) ≤ (Fintype.card J : ℝ) := by
  classical
  let v : J → EuclideanSpace ℝ D := fun j => (WithLp.equiv 2 (D → ℝ)).symm (f j)
  let U := Submodule.span ℝ (Set.range v)
  let b := stdOrthonormalBasis ℝ U
  let P : Matrix D D ℝ := Matrix.of fun a d => ∑ i, (b i).val a * (b i).val d
  have dot (x y : U) : ⟪x, y⟫_ℝ = ∑ c, x.val c * y.val c := by
    change ⟪x.val, y.val⟫_ℝ = _
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have fixes (x : U) (a : D) : (∑ c, P a c * x.val c) = x.val a := by
    let coord : U →ₗ[ℝ] ℝ :=
      { toFun := fun y => y.val a
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have expansion := congrArg coord (b.sum_repr' x)
    simp only [map_sum, map_smul, smul_eq_mul] at expansion
    refine Eq.trans ?_ expansion
    simp only [P, Matrix.of_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_assoc, ← mul_sum, ← dot]
    exact mul_comm _ _
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro a d
    simp only [P, Matrix.of_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · intro a d
    have col (c) : P c d = ∑ i, (b i).val c * (b i).val d := rfl
    simp only [col, mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul, fixes]
  · intro j a
    exact fixes ⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩ a
  · have unit (i) : (∑ a, (b i).val a * (b i).val a) = 1 := by
      rw [← dot, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
    simp only [P, Matrix.of_apply]
    rw [sum_comm]
    simp only [unit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast (show finrank ℝ U ≤ Fintype.card J from finrank_range_le_card (R := ℝ) v)

#print axioms projector
end ATG.Slices
