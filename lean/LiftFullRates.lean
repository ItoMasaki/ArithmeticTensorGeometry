import PrecisionLabels

/-! Remove the finite denominator loss along a growing sequence. The
selector hypothesis permits equality of the limiting log rate and k. -/

namespace ATG.Lift.Full
open ATG.Precision Filter Real

theorem growth {R T k : ℕ} {b h : ℕ → ℕ} (grow : Tendsto b atTop atTop)
    (sel : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, bits (2+h m) ≤ (k+ε)*b m)
    (bound : ∀ᶠ m in atTop, T^(b m) ≤ 4*(2+h m)*R^(b m)) :
    T ≤ 2^k * R := by
  by_contra! bad
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le _) bad
  by_cases zero : R = 0
  · obtain ⟨m,hm,hb⟩ := (bound.and (grow.eventually_gt_atTop 0)).exists
    rw [zero,zero_pow hb.ne',mul_zero] at hm
    exact (not_le.mpr (pow_pos hT _)) hm
  have pR : (0:ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
  have pT : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have p2 : 0 < log 2 := log_pos (by norm_num)
  have gap : (k:ℝ) * log 2 + log R < log T := by
    rw [← log_pow, ← log_mul (by positivity) pR.ne']
    exact log_lt_log (by positivity) (by exact_mod_cast bad)
  let ε := (log T - (k * log 2 + log R)) / (2 * log 2)
  have pe : 0 < ε := div_pos (sub_pos.mpr gap) (by positivity)
  have lim : Tendsto (fun m => (b m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow
  obtain ⟨m,hm,hs,hb⟩ := (bound.and ((sel ε pe).and
    (lim.eventually_gt_atTop (log 4 / (ε*log 2))))).exists
  have big := (div_lt_iff₀ (mul_pos pe p2)).mp hb
  have loss := (div_le_iff₀ p2).mp hs
  have comparison : (T:ℝ)^(b m) ≤ 4*(2+(h m:ℝ))*(R:ℝ)^(b m) := by exact_mod_cast hm
  have logs := log_le_log (pow_pos pT _) comparison
  rw [log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow] at logs
  push_cast at loss
  have eq : ε * (2*log 2) = log T - (k*log 2 + log R) :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [big,loss,logs,congrArg (fun x : ℝ => x * b m) eq]

#print axioms growth
end ATG.Lift.Full
