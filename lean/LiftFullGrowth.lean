import LiftExponent

/-! A rank comparison with an arbitrarily small copy exponent and a
linear denominator budget forces the original dimension inequality. -/
namespace ATG.Lift.Full
open Filter

/-- The height constant K can depend on the rate r. We choose r first,
then one positive length large enough to absorb the resulting factor. -/
theorem growth_copies {R T : ℕ}
    (bound : ∀ r : ℕ, 0 < r → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ j : ℕ, j^r ≤ 2^n ∧ T^n ≤ 4*(2+K*n)*(j*R^n)) : T ≤ R := by
  by_contra! bad
  by_cases zero : R = 0
  · obtain ⟨K,hK⟩ := bound 1 (by decide)
    obtain ⟨n,⟨j,_,le⟩,hn⟩ := (hK.and (eventually_gt_atTop 0)).exists
    rw [zero,zero_pow hn.ne',mul_zero,mul_zero] at le
    exact (not_le.mpr (pow_pos (zero ▸ bad : 0 < T) _)) le
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
  have inc : 1 < (T:ℝ)/R := (one_lt_div hR).mpr (by exact_mod_cast bad)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (4:ℝ) inc
  have pos : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hr
    norm_num at hr
  rw [div_pow,lt_div_iff₀ (pow_pos hR _)] at hr
  have gap : 4 * R^r < T^r := by exact_mod_cast hr
  obtain ⟨K,hK⟩ := bound r pos
  obtain ⟨n,⟨j,hj,h⟩,budget,hn⟩ :=
    (hK.and ((exponent_budget (K+1) r).and (eventually_gt_atTop 0))).exists
  have hpol : (4*(2+K*n))^r ≤ 2^n := by
    have lim := budget 1
    rw [pow_one,mul_one] at lim
    exact (Nat.pow_le_pow_left (show 4*(2+K*n) ≤ 4*((K+1)*n+1) by
      rw [add_mul,one_mul]; omega) _).trans lim
  apply (not_le.mpr gap)
  apply (Nat.pow_le_pow_iff_left hn.ne').mp
  calc
    (T^r)^n = (T^n)^r := by rw [← pow_mul,mul_comm, pow_mul]
    _ ≤ (4*(2+K*n)*(j*R^n))^r := Nat.pow_le_pow_left h _
    _ ≤ 2^n * (2^n * (R^n)^r) := by
      rw [mul_pow,mul_pow j]
      exact Nat.mul_le_mul hpol (Nat.mul_le_mul_right _ hj)
    _ = (4 * R^r)^n := by
      rw [← mul_assoc,← mul_pow, mul_pow 4,← pow_mul,← pow_mul R,
        mul_comm n r,show 2 * 2 = (4:ℕ) by decide]

#print axioms growth_copies
end ATG.Lift.Full
