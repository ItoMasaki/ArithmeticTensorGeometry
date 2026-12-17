import GeoGramMinimum
import GeoRmsPrice

/-! A triangular frame and its scale-free objective. The four capacities
are in side order 01, 03, 12, 23. Both diagonal supply branches are idle. -/
noncomputable section
namespace ATG.Geo
open Finset Real

def gramFrame (x : Fin 6 → ℝ) : Fin 4 → GramPoint :=
  ![0, !₂[x 0,0,0], !₂[x 1,x 2,0], !₂[x 3,x 4,x 5]]

def FrameValid (x : Fin 6 → ℝ) : Prop :=
  (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1

def frameWidth (x : Fin 6 → ℝ) : ℝ :=
  gaussianWidth univ univ_nonempty (gramFrame x)

def frameDistance (x : Fin 6 → ℝ) (i j : Fin 4) : ℝ :=
  dist (gramFrame x i) (gramFrame x j) / frameWidth x

def asymBits (d : Fin 4 → ℕ) : Fin 6 → ℕ := ![d 0,d 1,d 2,d 3,0,0]

def asymSides (D : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![D 0 1,D 0 3,D 1 2,D 2 3]

def asymPrice (d : Fin 4 → ℕ) (k : ℕ) (a b : ℝ) (D : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (k:ℝ) + log ((∑ i, (2:ℝ) ^ ((d i : ℝ) * asymSides D i)) + 2) / log 2 -
    (a * D 0 2 + b * D 1 3)

end ATG.Geo
