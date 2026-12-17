import PrecisionBudgetGrid
import PrecisionBudgetFrontier

/-! A finite set of demands for each fixed budget and selector. The
asymptotic criterion still ranges over unbounded integer budgets. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I] [DecidableEq I]
    {S : I → Finset ι} {w : I → ℝ} {δ C : ℝ}

/-- Fixed overhead is preserved exactly at the attainable peak budgets. -/
theorem budgetTest_iff_frontier (hw : ∀ i, 0 < w i) :
    BudgetTest S w δ C ↔ ∀ (i : I) (m k : ℕ) t,
      MinimalExcess w ((m : ℝ) * w i + C + (k : ℝ) * δ) t →
        ¬ target S t ≤ supply S (budgetCaps w ((m : ℝ) * w i)) k := by
  rw [← peakTest_iff_budgetTest S hw,peakTest_iff_multiples S hw]
  constructor
  · intro h i m k
    exact (demand_test_iff_frontier S hw _ _ k).mp (fun t => h i m t k)
  intro h i m t k
  exact (demand_test_iff_frontier S hw _ _ k).mpr (h i m k) t

/-- The demand threshold depends only on the total index n+k. The
normalized supply uses n units of total width and k selector bits. -/
def FrontierRateTest (S : I → Finset ι) (w : I → ℝ) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n+k → ∀ t,
    MinimalExcess w ((1+ε) * (((n:ℝ) + (k:ℝ))*δ)) t →
      ¬ target S t ≤ supply S (budgetCaps w ((n:ℝ)*δ)) k

theorem peakRateTest_iff_frontier (hw : ∀ i, 0 < w i) (hp : 0 < δ) :
    PeakRateTest S w δ ↔ FrontierRateTest S w δ := by
  rw [peakRateTest_iff_gridRateTest S hw hp]
  constructor
  · intro test ε he
    obtain ⟨N,h⟩ := test ε he
    exact ⟨N,fun n k large => (demand_test_iff_frontier S hw _ _ k).mp (h n k large)⟩
  intro test ε he
  obtain ⟨N,h⟩ := test ε he
  exact ⟨N,fun n k large => (demand_test_iff_frontier S hw _ _ k).mpr (h n k large)⟩

theorem BudgetTest.rate (test : BudgetTest S w δ C) (hw : ∀ i, 0 < w i) (hp : 0 < δ) :
    PeakRateTest S w δ :=
  ((peakTest_iff_budgetTest S hw).mpr test).rate hw hp

/-- If this criterion fails, a fixed positive relative excess persists at
arbitrarily large total indices. Each witness includes a modular comparison. -/
theorem not_peakRateTest_iff (hw : ∀ i, 0 < w i) (hp : 0 < δ) :
    ¬ PeakRateTest S w δ ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n k : ℕ, N ≤ n+k ∧ ∃ t,
        MinimalExcess w ((1+ε) * (((n:ℝ) + (k:ℝ))*δ)) t ∧
          target S t ≤ supply S (budgetCaps w ((n:ℝ)*δ)) k := by
  rw [peakRateTest_iff_frontier hw hp,FrontierRateTest]
  push_neg
  rfl

#print axioms budgetTest_iff_frontier
#print axioms peakRateTest_iff_frontier
#print axioms BudgetTest.rate
#print axioms not_peakRateTest_iff
end ATG.Precision
