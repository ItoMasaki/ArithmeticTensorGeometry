import GeoJointWeights

/-! The logarithm of the exponential sum measures the supply price
minus the demand price per unit of total width. -/
noncomputable section
namespace ATG.Geo
open Finset
open scoped Classical

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]

def jointMargin (A : J → I → ℝ) (q : J → ℝ) : ℝ :=
  Real.log (jointMass A q) / Real.log 2

/-- Supply bits including the selector, minus total demand bits,
on one cut and one branch. -/
def cutPayoff (D : Finset (Finset (Fin 4))) (T : B → Finset (Fin 4)) (t : B → ℕ)
    (S : I → Finset (Fin 4)) (x : I → ℕ) (k : ℕ) (j : ↥D) (i : I) : ℝ :=
  (k:ℝ) + (if Cross j.val (S i) then (x i : ℝ) else 0) -
    (∑ a, if Cross j.val (T a) then (t a : ℝ) else 0)

/-- One distribution serves all the indicated cuts. -/
def JointCover (A : J → I → ℝ) (p : I → ℝ) : Prop :=
  p ∈ stdSimplex ℝ I ∧ ∀ j, 0 ≤ rowSurplus A p j

end ATG.Geo
