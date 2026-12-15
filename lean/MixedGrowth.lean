import LiftExponent

/-! A fixed copy exponent suffices for the triangle. Taking fifteenth
powers leaves one factor of 2^n for the linear height loss and five
for the copies, since 2^6 · 48^15 < 64^15. -/
namespace ATG.Slices
open Filter ATG.Lift

theorem triangle_growth (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j^3 ≤ 2^n → (L*n+1)*(j*48^n) < 64^n := by
  filter_upwards [exponent_budget L 15, eventually_gt_atTop 0] with n budget hn
  intro j hj
  have height : (L*n+1)^15 ≤ 2^n := by
    have lim := budget 1
    rw [pow_one,mul_one] at lim
    exact (Nat.pow_le_pow_left (by omega : L*n+1 ≤ 4*(L*n+1)) 15).trans lim
  have copies : j^15 ≤ (2^5)^n := by
    rw [show 15 = 3*5 from rfl, pow_mul, ← pow_mul 2, mul_comm 5 n, pow_mul]
    exact Nat.pow_le_pow_left hj _
  apply (Nat.pow_lt_pow_iff_left (by decide : (15:ℕ) ≠ 0)).mp
  calc
    ((L*n+1)*(j*48^n))^15 = (L*n+1)^15 * (j^15 * (48^15)^n) := by
      rw [mul_pow,mul_pow j,← pow_mul 48,mul_comm n 15,pow_mul]
    _ ≤ 2^n * ((2^5)^n * (48^15)^n) :=
      Nat.mul_le_mul height (Nat.mul_le_mul_right _ copies)
    _ = (2^6 * 48^15)^n := by rw [← mul_assoc,← mul_pow,← mul_pow]; rfl
    _ < (64^15)^n := Nat.pow_lt_pow_left (by decide) hn.ne'
    _ = (64^n)^15 := by rw [← pow_mul,mul_comm,pow_mul]

#print axioms triangle_growth
end ATG.Slices
