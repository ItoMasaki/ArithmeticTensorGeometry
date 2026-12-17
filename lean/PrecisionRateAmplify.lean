import PrecisionRebatchCard
import PrecisionBudgetCriterion

/-! An unbounded family of exact repetitions eliminates the cost of
rounding and the additive constants in a rate test. For any finite
family the selector can always carry all the original branch names. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset Real

theorem amortize {T P : ℝ} (hp : 0 ≤ P)
    (estimate : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ r : ℕ, 0 < r →
      (r:ℝ)*T ≤ (1+ε)*((r:ℝ)*P)+C) : T ≤ P := by
  by_contra! fail
  let ε := (T-P)/(P+1)
  have he := (div_pos (sub_pos.mpr fail) (show 0 < P+1 by positivity))
  obtain ⟨C,h⟩ := estimate ε he
  have eq : ε*(P+1) = T-P := div_mul_cancel₀ _ (by positivity)
  obtain ⟨r,large⟩ := exists_nat_gt (max 0 (C/ε))
  have pos : 0 < (r:ℝ) := (le_max_left _ _).trans_lt large
  have gap := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt large)
  linarith only [gap,h r (by exact_mod_cast pos),congrArg (fun z => (r:ℝ)*z) eq]

variable {ι I : Type} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem demand_repeat (w : I → ℝ) (t : I → ℕ) (r : ℕ) :
    demandCost w (fun i => t i * r) = (r:ℝ) * demandCost w t := by
  simp only [demandCost,Nat.cast_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem peak_repeat_le (w : I → ℝ) (x : I → ℕ) (r : ℕ) :
    peakCost w (fun i => x i * r) ≤ (r:ℝ) * peakCost w x := by
  obtain ⟨i,eq⟩ := peak_at w (fun i => x i * r)
  rw [eq,Nat.cast_mul,mul_comm _ (r:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (cost_le_peak w x i) (Nat.cast_nonneg _)

private theorem tag_bits (k r : ℕ) :
    (2^k * Fintype.card I)^r ≤ 2^⌈(r:ℝ)*((k:ℝ)+bits (Fintype.card I))⌉₊ := by
  let l := ⌈(r:ℝ)*((k:ℝ)+bits (Fintype.card I))⌉₊
  have hp : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h : (r:ℝ)*((k:ℝ)+bits (Fintype.card I)) ≤ l := Nat.le_ceil _
  have lr : ((2:ℝ)^k * (Fintype.card I:ℝ))^r ≤ 2^l := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_mul (by positivity) hp.ne',log_pow,log_pow]
    have b := mul_le_mul_of_nonneg_right h (log_pos (by norm_num : (1:ℝ)<2)).le
    rw [mul_assoc,add_mul,bits,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne'] at b
    exact b
  exact_mod_cast lr

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq I]
    {S : I → Finset ι} {w : I → ℝ} {δ : ℝ}

/-- No uniformity in ε was assumed. The same explicit constant works
for every modular comparison, even when no support is the full set. -/
theorem PeakRateTest.peak (test : PeakRateTest S w δ)
    (hw : ∀ i, 0 < w i) (hp : 0 < δ) :
    PeakTest S w δ (δ * bits (Fintype.card I)) := by
  intro t x k rel
  have nb := bits_nonneg (Fintype.card I) Fintype.card_pos
  have np := peak_nonneg hw x
  apply amortize (by positivity)
  intro ε he
  obtain ⟨C,h⟩ := test ε he
  refine ⟨(1+ε)*(peakCost w x + δ) + C,fun r hr => ?_⟩
  let l := ⌈(r:ℝ)*((k:ℝ)+bits (Fintype.card I))⌉₊
  have cost := h _ _ _ (rebatch_card S t x k r l hr (tag_bits (I := I) k r) rel)
  rw [demand_repeat] at cost
  have cap := peak_repeat_le w x (r+1)
  rw [Nat.cast_add,Nat.cast_one] at cap
  have sel : (l:ℝ) ≤ (r:ℝ)*((k:ℝ)+bits (Fintype.card I))+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have bound := add_le_add cap (mul_le_mul_of_nonneg_right sel hp.le)
  refine cost.trans ?_
  linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ 1+ε by positivity)]

theorem peakRateTest_iff_fixed (hw : ∀ i, 0 < w i) (hp : 0 < δ) :
    PeakRateTest S w δ ↔ BudgetTest S w δ (δ * bits (Fintype.card I)) :=
  ⟨fun test => (peakTest_iff_budgetTest S hw).mp (test.peak hw hp),fun test => test.rate hw hp⟩

theorem frontierRateTest_iff_fixed (hw : ∀ i, 0 < w i) (hp : 0 < δ) :
    FrontierRateTest S w δ ↔ BudgetTest S w δ (δ * bits (Fintype.card I)) := by
  rw [← peakRateTest_iff_frontier hw hp,peakRateTest_iff_fixed hw hp]

#print axioms amortize
#print axioms demand_repeat
#print axioms peak_repeat_le
#print axioms PeakRateTest.peak
#print axioms peakRateTest_iff_fixed
#print axioms frontierRateTest_iff_fixed
end ATG.Precision
