import PrecisionBudgetNormalize

/-! Integer budgets in units of total width. The starting index can
depend on the relative tolerance. Only the sum of the budget index and
the selector count must be large. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I] [DecidableEq I]

def GridRateTest (S : I → Finset ι) (w : I → ℝ) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n+k → ∀ t,
    target S t ≤ supply S (budgetCaps w ((n:ℝ)*δ)) k →
      demandCost w t ≤ (1+ε) * (((n:ℝ) + (k:ℝ))*δ)

theorem peakRateTest_iff_gridRateTest (S : I → Finset ι) {w : I → ℝ} {δ : ℝ}
    (hw : ∀ i, 0 < w i) (hp : 0 < δ) : PeakRateTest S w δ ↔ GridRateTest S w δ := by
  constructor
  · intro rate ε he
    obtain ⟨C,bound⟩ := rate (ε/2) (by positivity)
    let N := ⌈C / (ε/2 * δ)⌉₊
    refine ⟨N,?_⟩
    intro n k large t rel
    have room : C ≤ ((n:ℝ) + k) * (ε/2 * δ) := by
      apply (div_le_iff₀ (by positivity)).mp
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast large
    have cap : peakCost w (budgetCaps w ((n:ℝ)*δ)) ≤ (n:ℝ)*δ :=
      (peak_le_iff_caps hw _ (by positivity)).mpr le_rfl
    refine (bound t _ k rel).trans ?_
    linarith only [room, mul_le_mul_of_nonneg_left cap (show 0 ≤ 1+ε/2 by positivity)]
  intro grid ε he
  obtain ⟨N,bound⟩ := grid ε he
  refine ⟨(1+ε)*((N:ℝ)+1)*δ,?_⟩
  intro t x k rel
  -- Rounding up dominates the original capacities. Shifting by N
  -- permits the use of the large-budget bound even at zero peak.
  let B := peakCost w x
  let n := N + ⌈B/δ⌉₊
  have cover : B ≤ (n:ℝ)*δ := by
    exact (div_le_iff₀ hp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _)))
  have dominate : x ≤ budgetCaps w ((n:ℝ)*δ) :=
    (peak_le_iff_caps hw x (by positivity)).mp cover
  have size : N ≤ n+k := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have price := bound n k size t (rel.trans (ATG.Geo.supply_bits_mono S _ _ k dominate))
  have round : (⌈B/δ⌉₊:ℝ)*δ ≤ B + δ := by
    have h := Nat.ceil_lt_add_one (div_nonneg (peak_nonneg hw x) hp.le)
    simpa only [B,add_mul,one_mul,div_mul_cancel₀ _ hp.ne'] using
      (mul_le_mul_of_nonneg_right h.le hp.le)
  refine price.trans ?_
  simp only [n,Nat.cast_add]
  change _ ≤ (1+ε)*(B + (k:ℝ)*δ) + _
  linarith only [mul_le_mul_of_nonneg_left round (show 0 ≤ 1+ε by positivity)]

#print axioms peakRateTest_iff_gridRateTest
end ATG.Precision
