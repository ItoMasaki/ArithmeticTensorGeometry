import CompareLift
import LiftTailBound

/-! Apply the concrete full-spectrum comparison. No digit-construction
or spectral-comparison hypothesis is required in these two corollaries. -/
noncomputable section
namespace ATG.Ordinary
open ATG.ModOrder ATG.Precision ATG.Lift Finset

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype I] [DecidableEq I] [Nonempty I] [RCLike K]
    {S : I → Finset ι} {D : ℕ}

theorem diagonal_grid (active : Active K S) (base : 2 ≤ D) (even : 2 ∣ D) :
    DiagonalLift (spectrum K S active) true D :=
  mixed_diagonal (spectralComparison K active) base even

theorem diagonal_grid_full (K : Type) [RCLike K] (full : ∃ i, S i = univ)
    (base : 2 ≤ D) (even : 2 ∣ D) :
    DiagonalLift (spectrum K S (active_of_full K full)) true D :=
  diagonal_grid (active_of_full K full) base even

#print axioms diagonal_grid
#print axioms diagonal_grid_full
end ATG.Ordinary
