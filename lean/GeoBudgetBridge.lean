import PrecisionBudgetTransfer
import GeoBudgetCutSharp
import GeoHilbert

/-! The ordinary TargetTest implies a scalar budget estimate. An equal-width
family crossing a common cut admits a direct high-precision bound, with no
assumption of a logarithmic price comparison. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Ordinary Finset Filter Asymptotics

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    [Nonempty I] {S : I → Finset ι}

section
variable {P : Cuts ι}

theorem Cuts.TargetTest.budget (test : P.TargetTest S)
    (hw : ∀ i, 0 < width P.w (S i)) (hp : 0 < width P.w univ) :
    BudgetTest S (fun i => width P.w (S i)) (width P.w univ)
      (width P.w univ * bits (Fintype.card I)) := by
  apply (peakTest_iff_budgetTest S hw).mp
  intro t x k rel
  exact (test t x k rel).trans (add_le_add (sumPrice_peak_bounds _ _ hp).2 le_rfl)

theorem crossing_budget_iff [Nonempty ι] (S : I → Finset ι) (L : Finset ι)
    (all : ∀ i, Cross L (S i)) {r δ C : ℝ} (hr : 0 < r) (hδ : r ≤ δ) :
    BudgetTest S (fun _ => r) δ C ↔ r * (Nat.log 2 (Fintype.card I) : ℝ) ≤ C := by
  rw [← peakTest_iff_budgetTest S (w := fun _ => r) (fun _ => hr),
    crossing_peak_iff S L all hr hδ]
end

variable [Nontrivial ι] {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [RCLike K] {D : ℕ} {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis}

theorem crossing_budget_bound (p : ι → E) (L : Finset ι) (all : ∀ i, Cross L (S i))
    (active : Active K S) (hs : ∀ i, (S i).Nonempty)
    {r : ℝ} (hr : 0 < r) (hw : ∀ i, hilbertWidth (S i) (hs i) p = r)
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
        (fun m => (n m : ℝ)) := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  simp only [← w] at hw bound ⊢
  have pos (i : I) : 0 < width P.w (S i) := hr.trans_eq (hw i).symm
  obtain ⟨i⟩ := ‹Nonempty I›
  have hp := (pos i).trans_le (width_mono P.w P.nn (subset_univ _))
  exact high_precision_of_budget active
    ((peakTest_iff_budgetTest S pos).mp (P.crossing_peak S L all hr hw))
    pos hp base even grow hd growth hc bound fast err

#print axioms Cuts.TargetTest.budget
#print axioms crossing_budget_iff
#print axioms crossing_budget_bound
end ATG.Geo
