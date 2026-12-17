import PrecisionBudget
import GeoSupplyMono

/-! For positive widths the peak cost and the greatest affordable menu
form a Galois connection on nonnegative budgets. Only budgets attained
by an integer multiple of one branch width need to be tested. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset

variable {ι I : Type} [Fintype I] [Nonempty I] {w : I → ℝ}

theorem peak_le_iff_caps (hw : ∀ i, 0 < w i) (x : I → ℕ) {B : ℝ} (hB : 0 ≤ B) :
    peakCost w x ≤ B ↔ x ≤ budgetCaps w B := by
  constructor
  · intro h i
    exact Nat.le_floor ((le_div_iff₀ (hw i)).mpr ((cost_le_peak w x i).trans h))
  intro h
  refine sup'_le _ _ fun i _ => ?_
  exact (le_div_iff₀ (hw i)).mp ((Nat.cast_le.mpr (h i)).trans
    (Nat.floor_le (div_nonneg hB (hw i).le)))

theorem budgetCaps_peak_le (hw : ∀ i, 0 < w i) {B : ℝ} (hB : 0 ≤ B) :
    peakCost w (budgetCaps w B) ≤ B :=
  (peak_le_iff_caps hw _ hB).mpr le_rfl

theorem le_normalized (hw : ∀ i, 0 < w i) (x : I → ℕ) :
    x ≤ budgetCaps w (peakCost w x) :=
  (peak_le_iff_caps hw _ (peak_nonneg hw _)).mp le_rfl

theorem peak_normalized (hw : ∀ i, 0 < w i) (x : I → ℕ) :
    peakCost w (budgetCaps w (peakCost w x)) = peakCost w x := by
  refine le_antisymm (budgetCaps_peak_le hw (peak_nonneg hw _)) ?_
  obtain ⟨i,hi⟩ := peak_at w x
  exact hi.le.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_normalized hw x i))
    (hw i).le).trans (cost_le_peak _ _ _))

theorem caps_round_trip (hw : ∀ i, 0 < w i) {B : ℝ} (hB : 0 ≤ B) :
    budgetCaps w (peakCost w (budgetCaps w B)) = budgetCaps w B := by
  apply le_antisymm _ (le_normalized hw _)
  exact (peak_le_iff_caps hw _ hB).mp ((peak_normalized hw _).le.trans
    (budgetCaps_peak_le hw hB))

variable [Fintype ι] [DecidableEq ι] [DecidableEq I] {δ C : ℝ}

omit [DecidableEq I] in
theorem normalized_supply (S : I → Finset ι) (hw : ∀ i, 0 < w i)
    (x : I → ℕ) (k : ℕ) :
    supply S x k ≤ supply S (budgetCaps w (peakCost w x)) k :=
  Geo.supply_bits_mono S _ _ k (le_normalized hw x)

theorem peakTest_iff_budgetTest (S : I → Finset ι) (hw : ∀ i, 0 < w i) :
    PeakTest S w δ C ↔ BudgetTest S w δ C := by
  constructor
  · intro test B hB t k rel
    exact (test t _ k rel).trans (add_le_add_right
      (add_le_add_right (budgetCaps_peak_le hw hB) _) _)
  intro test t x k rel
  exact test _ (peak_nonneg hw x) t k (rel.trans (normalized_supply S hw x k))

/-- At fixed overhead, no real search variable is required. -/
theorem peakTest_iff_multiples (S : I → Finset ι) (hw : ∀ i, 0 < w i) :
    PeakTest S w δ C ↔ ∀ (i : I) (m : ℕ) t k,
      target S t ≤ supply S (budgetCaps w ((m : ℝ) * w i)) k →
        demandCost w t ≤ (m : ℝ) * w i + C + (k : ℝ) * δ := by
  constructor
  · intro test i m
    exact (peakTest_iff_budgetTest S hw).mp test _ (mul_nonneg (Nat.cast_nonneg _) (hw i).le)
  intro test t x k rel
  obtain ⟨i,hi⟩ := peak_at w x
  have h := rel.trans (normalized_supply S hw x k)
  rw [hi] at h ⊢
  exact test i (x i) t k h

#print axioms peak_le_iff_caps
#print axioms budgetCaps_peak_le
#print axioms le_normalized
#print axioms peak_normalized
#print axioms caps_round_trip
#print axioms normalized_supply
#print axioms peakTest_iff_budgetTest
#print axioms peakTest_iff_multiples
end ATG.Precision
