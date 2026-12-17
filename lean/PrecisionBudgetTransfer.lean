import PrecisionBudgetCriterion
import LiftTailSpectrum

/-! Concrete high-precision lower bounds using only normalized comparisons.
The family of sites, the supports and the positive weights are arbitrary.
The ordinary spectrum, growth and error hypotheses are unchanged. -/
noncomputable section
namespace ATG.Ordinary
open ATG.ModOrder ATG.Precision Filter Asymptotics

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype I] [DecidableEq I] [Nonempty I] [RCLike K]
    {S : I → Finset ι} {D : ℕ} {w : I → ℝ} {δ : ℝ}
    {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis}

/-- The criterion excludes only minimal excessive demands, at integer
supply budgets and sufficiently large total indices. -/
theorem high_precision_of_frontier (active : Active K S) (test : FrontierRateTest S w δ)
    (hw : ∀ i, 0 < w i) (hp : 0 < δ)
    (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m)
    (bound : ∀ m, SpectralBound (spectrum K S active) w (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * w i) -
      (c m + bits (2+h m) * δ))) =o[atTop] (fun m => (n m : ℝ)) :=
  high_precision_of_rate (selector := true) (lattice := true) (h := h)
    ((peakRateTest_iff_frontier hw hp).mpr test)
    (fun u _ t x k b => diagonal_grid active base even t x k b (fun m => h (u m)))
    hw hp base grow hd growth hc bound
    (RatedNoise.eventually_noise (Y := fun m => (labels S (d m)).entries) base fast err)

/-- A uniform additive estimate at every scalar budget suffices. -/
theorem high_precision_of_budget {C : ℝ} (active : Active K S) (test : BudgetTest S w δ C)
    (hw : ∀ i, 0 < w i) (hp : 0 < δ)
    (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m)
    (bound : ∀ m, SpectralBound (spectrum K S active) w (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * w i) -
      (c m + bits (2+h m) * δ))) =o[atTop] (fun m => (n m : ℝ)) :=
  high_precision_of_frontier active ((peakRateTest_iff_frontier hw hp).mp (test.rate hw hp))
    hw hp base even grow hd growth hc bound fast err

#print axioms high_precision_of_frontier
#print axioms high_precision_of_budget
end ATG.Ordinary
