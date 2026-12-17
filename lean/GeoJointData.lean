import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A row indexes a cut and a column indexes a supply branch.
Scores are measured in bits. Probabilities of zero contribute zero
to the entropy. -/
noncomputable section
namespace ATG.Geo
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

def entropyBits (p : I → ℝ) : ℝ :=
  -(∑ i, p i * Real.log (p i)) / Real.log 2

def gibbsBits (v : I → ℝ) (i : I) : ℝ :=
  (2:ℝ) ^ v i / ∑ l, (2:ℝ) ^ v l

def jointScore (A : J → I → ℝ) (q : J → ℝ) (i : I) : ℝ :=
  ∑ j, q j * A j i

def jointMass (A : J → I → ℝ) (q : J → ℝ) : ℝ :=
  ∑ i, (2:ℝ) ^ jointScore A q i

/-- Expected surplus on one cut with the same branch distribution
and the same entropy term on every cut. -/
def rowSurplus (A : J → I → ℝ) (p : I → ℝ) (j : J) : ℝ :=
  entropyBits p + ∑ i, p i * A j i

end ATG.Geo
