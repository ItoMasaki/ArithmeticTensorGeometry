import LiftSharedGrowth

/-! Split the accuracy budget between truncation and local rounding.
The per-return overhead is paid out of the repetition count b. -/
namespace ATG.Shared.Budgeted

theorem pay {D b M h r q cut G a C H₀ l g d L F : ℕ} {K : ℝ}
    (hd : 2 ≤ D) (hm : M ≤ H₀*b) (hr : h*(r-1) ≤ H₀*b) (over : l*(g+1) ≤ b)
    (amp : K ≤ (D : ℝ)^(L*b)) (hf : F = L+(C+a+(G+1)))
    (prec : (H₀+H₀+2+d+(C+a+(G+1)))*b ≤ q*(cut+1)) :
    (D : ℝ)^((G+1)*b) * max ((D : ℝ)^(M+h*(r-1)) * (D : ℝ)^(b+l*(g+1)+d*b) *
      (((D : ℝ)^q)⁻¹)^(cut+1)) (K * ((D : ℝ)^(F*b))⁻¹) ≤ ((D : ℝ)^((C+a)*b))⁻¹ := by
  have one : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have pos := lt_of_lt_of_le zero_lt_one one
  have bound {x y : ℕ} (le : x + (C+a+(G+1))*b ≤ y) :
      (D : ℝ)^x * ((D : ℝ)^y)⁻¹ ≤ ((D : ℝ)^((C+a+(G+1))*b))⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,← pow_add]
    exact pow_le_pow_right₀ one le
  trans (D : ℝ)^((G+1)*b) * ((D : ℝ)^((C+a+(G+1))*b))⁻¹
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply max_le
    · rw [← pow_add,inv_pow,← pow_mul]
      exact bound (le_trans (by nlinarith only [hm,hr,over]) prec)
    · exact (mul_le_mul_of_nonneg_right amp (by positivity)).trans
        (bound (by rw [hf,add_mul L]))
  · rw [add_mul (C+a),pow_add]
    exact le_of_eq (by field_simp; ring)

theorem charge_rate {D n H : ℕ} (hd : 2 ≤ D) (hn : 1 ≤ n) :
    4*(H*n+1) ≤ D^((H+3)*n) := by
  calc
    _ ≤ 4 * 2^(H*n) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
    _ = 2^(2+H*n) := by rw [pow_add]; norm_num
    _ ≤ D^((H+3)*n) := (Nat.pow_le_pow_left hd _).trans
      (Nat.pow_le_pow_right (by omega) (by rw [add_mul]; omega))

#print axioms pay
#print axioms charge_rate
end ATG.Shared.Budgeted
