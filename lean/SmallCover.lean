import SmallProjector
import SmallRebuild
import SliceLower

/-! Test a tensor against products of generators. If every such test
vanishes, the complementary projections must cover its entire mass. -/
namespace ATG.Slices
open ATG.ModOrder Finset Module
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
  {X : Key A → ℝ}

/-- An isotropic tensor surviving no product test must lose at least
one normalized unit of dimension. The sets need not be subspaces. -/
theorem generator_cover (hX : Isotropic X) (pos : 0 < mass X)
    (S : ∀ i, Set (A i → ℝ))
    (zero : ∀ u : ∀ i, A i → ℝ, (∀ i, u i ∈ S i) → contract X u = 0) :
    1 ≤ ∑ i, (finrank ℝ ((A i → ℝ) ⧸ Submodule.span ℝ (S i)) : ℝ) /
      (Fintype.card (A i) : ℝ) := by
  choose P symm idem trace ker using fun i => complement_projector (Submodule.span ℝ (S i))
  simp_rw [← trace]
  apply weighted_cover hX pos P symm idem
  intro Z hZ
  let row (x : Key A) (i : ι) (b : A i) : ℝ :=
    (if x i = b then 1 else 0) - P i (x i) b
  have member (x : Key A) (i : ι) : row x i ∈ Submodule.span ℝ (S i) :=
    complement_row (symm i) (idem i) (ker i) (x i)
  have swap (x y : Key A) (i : ι) : row x i (y i) = row y i (x i) := by
    simp only [row, symm i (x i) (y i), eq_comm]
  calc
    pairing Z X = ∑ y, contract Z (row y) * X y := by
      exact sum_congr rfl fun y _ => congrArg (· * X y) (kernel_rebuild P Z hZ y).symm
    _ = ∑ x, Z x * contract X (row x) := by
      simp only [contract, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [swap y x]
      ring
    _ = 0 := sum_eq_zero fun x _ => by rw [contract_span X S zero _ (member x), mul_zero]

#print axioms generator_cover
end ATG.Slices
