import SliceAction

/-! For commuting coordinate projections, the squared norm lost by
removing all their ranges is at most the sum of the individual losses.
The coverage assumption is phrased using the common kernel, so it can
also be used without an explicit decomposition. -/
namespace ATG.Slices
open ATG.ModOrder Finset
open scoped Classical

variable {ι : Type} [DecidableEq ι] [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]

theorem mass_nonneg (X : Key A → ℝ) : 0 ≤ mass X :=
  sum_nonneg fun _ _ => mul_self_nonneg _

variable (P : ∀ i, Matrix (A i) (A i) ℝ)
  (symm : ∀ i a b, P i a b = P i b a)
  (idem : ∀ i a b, (∑ c, P i a c * P i c b) = P i a b)

include symm idem

theorem mass_act (i : ι) (X : Key A → ℝ) :
    mass (act i (P i) X) = pairing X (act i (P i) X) := by
  change pairing (act i (P i) X) (act i (P i) X) = _
  rw [← act_adjoint i (symm i), act_idem i (idem i)]

theorem mass_residual (i : ι) (X : Key A → ℝ) :
    mass (X - act i (P i) X) = mass X - mass (act i (P i) X) := by
  change pairing (X - act i (P i) X) (X - act i (P i) X) =
    pairing X X - pairing (act i (P i) X) (act i (P i) X)
  rw [pairing_sub_right, pairing_sub_left, pairing_sub_left,
    ← act_adjoint i (symm i) X X, ← act_adjoint i (symm i) X (act i (P i) X),
    act_idem i (idem i)]
  ring

theorem projection_cover (s : Finset ι) (X : Key A → ℝ)
    (covered : ∀ Z : Key A → ℝ, (∀ i ∈ s, act i (P i) Z = 0) → pairing Z X = 0) :
    mass X ≤ ∑ i ∈ s, mass (act i (P i) X) := by
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [sum_empty]
    exact (covered X (by simp)).le
  | @insert i s hi ih =>
    have residual : mass (X - act i (P i) X) ≤ ∑ j ∈ s, mass (act j (P j) X) := by
      refine le_trans (ih _ ?_) (sum_le_sum fun j hj => ?_)
      · intro Z hZ
        rw [pairing_sub_right, act_adjoint i (symm i), ← pairing_sub_left]
        apply covered
        intro j hj
        rw [act_sub]
        rcases mem_insert.mp hj with rfl | hj
        · rw [act_idem _ (idem _), sub_self]
        · have ne : j ≠ i := fun h => hi (h ▸ hj)
          rw [act_comm ne, hZ j hj, act_zero, sub_self]
      · have ne : j ≠ i := fun h => hi (h ▸ hj)
        rw [act_sub, act_comm ne, mass_residual P symm idem]
        exact sub_le_self _ (mass_nonneg _)
    rw [sum_insert hi]
    rw [mass_residual P symm idem] at residual
    exact sub_le_iff_le_add'.mp residual

#print axioms mass_residual
#print axioms projection_cover
end ATG.Slices
