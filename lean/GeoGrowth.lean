import LiftFullGrowth

/-! Weighted branch counts need not be integers. Even with a linear
height penalty and a rate-dependent constant, subexponentially many
copies cannot increase the real exponential growth rate. -/
namespace ATG.Geo
open ATG.Lift Filter

theorem growth_real {T R : ℝ} (hR : 0 < R)
    (bound : ∀ r : ℕ, 0 < r → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ j : ℕ, j^r ≤ 2^n ∧ T^n ≤ (↑(4*(2+K*n) : ℕ) : ℝ) * ((j:ℝ)*R^n)) :
    T ≤ R := by
  by_contra! bad
  have hT := hR.trans bad
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (4:ℝ) ((one_lt_div hR).mpr bad)
  have pos : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hr
    norm_num at hr
  rw [div_pow,lt_div_iff₀ (pow_pos hR _)] at hr
  obtain ⟨K,hK⟩ := bound r pos
  obtain ⟨n,⟨j,hj,h⟩,budget,hn⟩ :=
    (hK.and ((exponent_budget (K+1) r).and (eventually_gt_atTop 0))).exists
  have hpol : (4*(2+K*n))^r ≤ 2^n := by
    have lim := budget 1
    rw [pow_one,mul_one] at lim
    exact (Nat.pow_le_pow_left (show 4*(2+K*n) ≤ 4*((K+1)*n+1) by
      rw [add_mul,one_mul]; omega) _).trans lim
  apply not_le.mpr (pow_lt_pow_left₀ hr (by positivity) hn.ne')
  calc
    (T^r)^n = (T^n)^r := by rw [← pow_mul,mul_comm, pow_mul]
    _ ≤ ((↑(4*(2+K*n) : ℕ) : ℝ) * ((j:ℝ)*R^n))^r :=
      pow_le_pow_left₀ (by positivity) h _
    _ ≤ 2^n * (2^n * (R^n)^r) := by
      rw [mul_pow,mul_pow (j:ℝ)]
      exact mul_le_mul (by exact_mod_cast hpol)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity))
        (by positivity) (by positivity)
    _ = (4 * R^r)^n := by
      rw [← mul_assoc,← mul_pow,mul_pow 4,← pow_mul,← pow_mul R,
        mul_comm n r,show 2 * 2 = (4:ℝ) by norm_num]

/-- A fixed polynomial cost can be absorbed into the copy count by
reserving half the allowable copy exponent for that polynomial. -/
theorem growth_poly {T R : ℝ} (hR : 0 < R) (p : ℕ)
    (bound : ∀ r : ℕ, 0 < r → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ j : ℕ, j^r ≤ 2^n ∧ T^n ≤ (↑(2*(n+1)^p : ℕ) : ℝ) *
        ((↑(4*(2+K*n) : ℕ) : ℝ) * ((j:ℝ)*R^n))) :
    T ≤ R := by
  apply growth_real hR
  intro r hr
  obtain ⟨K,hK⟩ := bound (2*r) (by omega)
  refine ⟨K,?_⟩
  filter_upwards [hK,exponent_budget 1 ((p+1)*(2*r))] with n h budget
  obtain ⟨j,hj,le⟩ := h
  have hpoly : (2*(n+1)^p)^(2*r) ≤ 2^n := by
    have b := budget 1
    rw [pow_one,mul_one,one_mul,pow_mul] at b
    apply (Nat.pow_le_pow_left _ _).trans b
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  refine ⟨2*(n+1)^p*j,?_,le.trans_eq ?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul,mul_comm r,mul_pow,sq (2^n)]
    exact Nat.mul_le_mul hpoly hj
  · rw [Nat.cast_mul (2*(n+1)^p) j]
    ring

#print axioms growth_real
#print axioms growth_poly
end ATG.Geo
