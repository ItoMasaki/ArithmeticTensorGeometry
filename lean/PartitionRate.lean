import LiftExponent

/-! With a linear height budget the loss is subexponential. For each
positive integer s, raise the inequality to power s and absorb the loss in a
single factor of 2^n, uniformly in the number of terms. -/
namespace ATG.Partition
open Filter ATG.Lift

theorem mixed_rate (K p s : ℕ) (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2^(p*n) ≤ r * (2*(K*n) + 3*(p*n) + 1) →
      2^((s*p - 1)*n) ≤ r^s := by
  filter_upwards [exponent_budget (2*K + 3*p) s] with n budget
  intro r cost
  by_cases hp : p = 0
  · have hr : 0 < r := Nat.pos_of_ne_zero fun hz => by simp [hz,hp] at cost
    simpa only [hp,mul_zero,Nat.zero_sub,zero_mul,pow_zero] using
      (Nat.succ_le_of_lt (pow_pos hr s))
  have loss : (2*(K*n) + 3*(p*n) + 1)^s ≤ 2^n := by
    have lim := budget 1
    rw [pow_one,mul_one,add_mul,mul_assoc 2 K,mul_assoc 3 p] at lim
    exact (Nat.pow_le_pow_left (by omega) _).trans lim
  have sp : 1 ≤ s*p := Nat.mul_pos hs (Nat.pos_of_ne_zero hp)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^n)
  calc
    _ = (2^(p*n))^s := by
      rw [← pow_add,← pow_mul,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel sp,
        mul_comm (p*n) s,← mul_assoc s p]
    _ ≤ (r * (2*(K*n) + 3*(p*n) + 1))^s := Nat.pow_le_pow_left cost _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ loss

#print axioms mixed_rate
end ATG.Partition
