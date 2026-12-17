import PrecisionBudgetCriterion
import PrecisionBudgetSharp

/-! Exact comparison with the log-sum price, without requiring a cut
representation of the widths. A sparse sequence of selector-free tests
is a necessary condition. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    [DecidableEq I] {S : I → Finset ι} {w : I → ℝ} {δ : ℝ}

def LogTest (S : I → Finset ι) (w : I → ℝ) (δ : ℝ) : Prop :=
  ∀ t x k, target S t ≤ supply S x k →
    demandCost w t ≤ sumPrice w x δ + (k:ℝ)*δ

/-- At arbitrarily large budgets for each tolerance, test only the
minimal demands on a single normalized menu, with no selector. -/
def SparseTest (S : I → Finset ι) (w : I → ℝ) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ t,
    MinimalExcess w ((1+ε)*((n:ℝ)*δ)) t →
      ¬ target S t ≤ supply S (budgetCaps w ((n:ℝ)*δ)) 0

theorem LogTest.rate (test : LogTest S w δ) (hw : ∀ i, 0 < w i) (hp : 0 < δ) :
    PeakRateTest S w δ := by
  have peak : PeakTest S w δ (δ * bits (Fintype.card I)) := fun t x k rel =>
    (test t x k rel).trans (add_le_add (sumPrice_peak_bounds _ _ hp).2 le_rfl)
  exact peak.rate hw hp

theorem PeakRateTest.sparse (test : PeakRateTest S w δ) (hw : ∀ i, 0 < w i) (hp : 0 < δ) :
    SparseTest S w δ := by
  intro ε he N
  obtain ⟨M,h⟩ := (peakRateTest_iff_frontier hw hp).mp test ε he
  refine ⟨max M N,le_max_right _ _,?_⟩
  simpa only [Nat.cast_zero,add_zero] using h (max M N) 0 (by simp)

#print axioms LogTest.rate
#print axioms PeakRateTest.sparse
end ATG.Precision
