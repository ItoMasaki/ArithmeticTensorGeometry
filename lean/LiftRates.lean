import LiftCore

/-! Integer thresholds used to recover exact diagonal dimension
inequalities from estimates with a logarithmic denominator penalty. -/
namespace ATG.Lift
open ATG.Precision

theorem bits_bound {h n k : ℕ} (hsel : bits (2+h) < (n:ℝ)*k) :
    2+h ≤ 2^(k*n+1) := by
  apply le_trans (b := 2^(k*n)) _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply Real.log_le_log_iff (by positivity) (by positivity) |>.mp
  rw [Real.log_pow, Nat.cast_mul, mul_comm (k:ℝ)]
  exact ((div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hsel).le

theorem pair_size {n t x k h s : ℕ} (hn : 4 ≤ n) (cost : 2+h ≤ 2^(k*n+1))
    (lb : (2^t)^n ≤ 4*(2+h)*s) (ub : s < (2^x)^n) : t ≤ x+k := by
  by_contra! bad
  have big : 4*(2+h) ≤ 2^(k*n) * 2^n := by
    calc
      _ ≤ 4 * 2^(k*n+1) := Nat.mul_le_mul_left 4 cost
      _ = 2^(k*n) * 2^3 := by rw [pow_succ]; ring
      _ ≤ 2^(k*n) * 2^n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  apply (not_lt_of_ge lb)
  calc
    _ < 4*(2+h)*(2^x)^n := Nat.mul_lt_mul_of_pos_left ub (by positivity)
    _ ≤ 2^(k*n)*2^n*(2^x)^n := Nat.mul_le_mul_right _ big
    _ = (2^(x+k+1))^n := by
      rw [pow_add, pow_add, mul_pow, mul_pow, pow_mul, pow_one]
      ring
    _ ≤ (2^t)^n := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) bad) _

private theorem gap (n : ℕ) (hn : 32 ≤ n) : 16*n^4 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have inc := Nat.pow_le_pow_left (show 8*(n+1) ≤ 9*n by omega) 4
    have hn4 : 0 < n^4 := pow_pos (by omega) _
    rw [pow_succ 2]
    rw [mul_pow,mul_pow] at inc
    norm_num at inc
    omega

theorem grid_forces {n K j : ℕ} (hn : 16*(K+2) ≤ n) (pos : 1 ≤ n)
    (size : 2^n ≤ 4*(2+K*n)*j) (copies : j^2 ≤ 2^n) : False := by
  have lim : 2+K*n ≤ n^2 := by
    nlinarith only [Nat.mul_le_mul_right n (show K+2 ≤ n by omega),pos]
  have small : (4*(2+K*n))^2 < 2^n := by
    calc
      _ ≤ (4*n^2)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 lim) _
      _ = 16*n^4 := by ring
      _ < 2^n := gap _ (by omega)
  have bound := Nat.pow_le_pow_left size 2
  rw [mul_pow,sq (2^n)] at bound
  exact (not_lt_of_ge bound) ((Nat.mul_le_mul_left _ copies).trans_lt
    (Nat.mul_lt_mul_of_pos_right small (by positivity)))

#print axioms bits_bound
#print axioms pair_size
#print axioms grid_forces
end ATG.Lift
