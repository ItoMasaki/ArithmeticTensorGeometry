import GeoRateUniversal
import PrecisionRateEvaluation
import PrecisionBudgetTransfer

/-! A precise interface to the Euclidean modular flat theorem.
The existence of the spectral point is an explicit premise. Its values
are prescribed only on the binary diagonals of the indicated grid. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Ordinary Finset Filter Asymptotics

def GridPoint (m : ℕ) : Prop :=
  ∃ P : ModularPoint (GridSite m), ∀ a : MenuLabel (GridSite m),
    P.Φ (ATG.Precision.diag (fullMenu _ a) 1) =
      (2:ℝ)^(menuWidth (gridPlacement m) a / hilbertWidth univ univ_nonempty (gridPlacement m))

theorem GridPoint.sparse {m : ℕ} (point : GridPoint m) : GridSparse m := by
  obtain ⟨P,law⟩ := point
  have hw := menuWidth_pos (grid_injective m)
  exact P.sparse hw (hw (fullLabel _)) law

/-- Only a cofinal sequence of grids needs calibrated points.
There is no compatibility assumption between their evaluations. -/
theorem universalRate_of_gridPoints (points : ∃ᶠ m in atTop, GridPoint m) : UniversalRate :=
  rate_of_grids (points.mono fun _ p => p.sparse)

variable {ι I E : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype I] [DecidableEq I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : I → Finset ι}

theorem normalized_comparison (points : ∃ᶠ m in atTop, GridPoint m)
    (p : ι → E) (hs : ∀ i, (S i).Nonempty)
    (hw : ∀ i, 0 < hilbertWidth (S i) (hs i) p) (hp : 0 < hilbertWidth univ univ_nonempty p) :
    FrontierRateTest S (fun i => hilbertWidth (S i) (hs i) p)
      (hilbertWidth univ univ_nonempty p) :=
  (peakRateTest_iff_frontier hw hp).mp
    (universalRate_of_gridPoints points ι I S hs E p hw hp)

theorem exact_comparison (points : ∃ᶠ m in atTop, GridPoint m)
    (p : ι → E) (hs : ∀ i, (S i).Nonempty)
    (hw : ∀ i, 0 < hilbertWidth (S i) (hs i) p) (hp : 0 < hilbertWidth univ univ_nonempty p) :
    LogTest S (fun i => hilbertWidth (S i) (hs i) p)
      (hilbertWidth univ univ_nonempty p) :=
  (hilbertMenuRate_iff_log ι).mp (universalRate_of_gridPoints points ι) I S hs E p hw hp

variable {K : Type} [RCLike K] {D : ℕ} {n h : ℕ → ℕ}
    {d : ℕ → I → ℕ} {c : ℕ → ℝ} {Y : ∀ m, Data K (labels S (d m)).axis}

/-- The analytic and arithmetic assumptions are those of the ordinary
high-precision theorem. The sole geometric input is the grid hypothesis. -/
theorem high_precision_of_gridPoints (points : ∃ᶠ m in atTop, GridPoint m)
    (p : ι → E) (active : Active K S) (hs : ∀ i, (S i).Nonempty)
    (hw : ∀ i, 0 < hilbertWidth (S i) (hs i) p) (hp : 0 < hilbertWidth univ univ_nonempty p)
    (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m)
    (bound : ∀ m, SpectralBound (spectrum K S active)
      (fun i => hilbertWidth (S i) (hs i) p) (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * hilbertWidth (S i) (hs i) p) -
      (c m + bits (2+h m) * hilbertWidth univ univ_nonempty p))) =o[atTop]
        (fun m => (n m : ℝ)) :=
  high_precision_of_frontier active (normalized_comparison points p hs hw hp)
    hw hp base even grow hd growth hc bound fast err

#print axioms GridPoint.sparse
#print axioms universalRate_of_gridPoints
#print axioms normalized_comparison
#print axioms exact_comparison
#print axioms high_precision_of_gridPoints
end ATG.Geo
