import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact zero tests for a bounded sum of local integer exponents.
The real interpolation coefficients are used only inside the decomposition.
The full test always returns an integer in {0,1} on its stated domain. -/
noncomputable section
namespace ATG.Boundary.Copy
open Matrix Finset

variable {B : ℕ}

/-- Extract the middle coefficient after shifting exponents by B. -/
def weights (r : Fin (2*B+1) → ℝ) (i : Fin (2*B+1)) : ℝ :=
  (vandermonde r)⁻¹ ⟨B,by omega⟩ i * r i ^ B

theorem zero_test (r : Fin (2*B+1) → ℝ) (pos : ∀ i, 0 < r i)
    (inj : Function.Injective r) (t : ℤ) (ht : |t| ≤ B) :
    ∑ i, weights r i * r i ^ t = if t = 0 then 1 else 0 := by
  obtain ⟨lo,hi⟩ := abs_le.mp ht
  let mid : Fin (2*B+1) := ⟨B,by omega⟩
  let j : Fin (2*B+1) := ⟨((B:ℤ)+t).toNat,by omega⟩
  have shift : (B:ℤ)+t = j.val := by unfold j; simp; omega
  have hit : mid = j ↔ t = 0 := by
    rw [Fin.ext_iff]
    change B = ((B:ℤ)+t).toNat ↔ t = 0
    omega
  have hu : IsUnit (vandermonde r).det :=
    isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr inj)
  calc
    _ = ((vandermonde r)⁻¹ * vandermonde r) mid j := by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro i _
      rw [weights, mul_assoc, ← zpow_natCast (r i) B, ← zpow_add₀ (pos i).ne',
        shift, zpow_natCast]
      rfl
    _ = _ := by simp only [nonsing_inv_mul _ hu, one_apply, hit]

#print axioms zero_test

private theorem factor {J : Type} (r : ℝ) (hr : 0 < r) (f : J → ℤ) (s : Finset J) :
    ∏ j ∈ s, r ^ f j = r ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, ih, zpow_add₀ hr.ne']

/-- One product of local operations per node, with no restriction on the
sign of each local exponent. Only the total exponent needs to be bounded. -/
theorem local_test {J : Type} [Fintype J] (r : Fin (2*B+1) → ℝ)
    (pos : ∀ i, 0 < r i) (inj : Function.Injective r)
    (f : J → ℤ) (hf : |∑ j, f j| ≤ B) :
    ∑ i, weights r i * (∏ j, r i ^ f j) = if ∑ j, f j = 0 then 1 else 0 := by
  simp_rw [factor _ (pos _) f]
  exact zero_test r pos inj _ hf

def nodes (B : ℕ) (i : Fin (2*B+1)) : ℝ := (i.val : ℝ) + 1

theorem interpolation {J : Type} [Fintype J] (f : J → ℤ) (hf : |∑ j, f j| ≤ B) :
    ∑ i, weights (nodes B) i * (∏ j, nodes B i ^ f j) =
      if ∑ j, f j = 0 then 1 else 0 := by
  apply local_test _ _ _ f hf
  · intro i
    unfold nodes
    positivity
  · intro i j h
    unfold nodes at h
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))

#print axioms local_test
#print axioms interpolation
end ATG.Boundary.Copy
