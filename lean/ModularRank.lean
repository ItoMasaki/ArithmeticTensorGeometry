import GeoCut
import PrecisionRatePoint
import Mathlib.Data.Matrix.Rank

/-! Flatten along a cut. Indexing both sides by whole keys repeats
rows or columns but avoids choosing base points for unused axes. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cutRank (L : Finset ι) (X : Based ι) : ℕ :=
  (Matrix.of fun x y : Key X.axis => X.entries (mix L x y)).rank

end ATG.Geo
