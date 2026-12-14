import LiftCore

/-! A denominator exponent strictly below the requested accuracy leaves
no nonzero grid residual. The high coefficient can still be unbounded. -/

namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset
variable {K : Type} [RCLike K]

private theorem grid_zero {D h q : ℕ} {l : K} (hd : 2 ≤ D) (lt : h < q)
    (small : ‖l‖ ≤ ((D : ℝ)^q)⁻¹) (clear : ∃ w : ℤ, (D : K)^h * l = w) :
    l = 0 := by
  obtain ⟨w,hw⟩ := clear
  have hD : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have pos : (0 : ℝ) < D := zero_lt_one.trans hD
  have bound : ‖(w : K)‖ < 1 := by
    rw [← hw,norm_mul,norm_pow,RCLike.norm_natCast]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left small (pow_nonneg pos.le h))
    rw [← div_eq_mul_inv,div_lt_one (pow_pos pos q)]
    exact pow_lt_pow_right₀ hD lt
  have wz : w = 0 := by
    rw [← RCLike.ofReal_intCast,RCLike.norm_ofReal] at bound
    have hw' : |w| < 1 := by exact_mod_cast bound
    rw [abs_lt] at hw'
    omega
  rw [wz,Int.cast_zero] at hw
  exact (mul_eq_zero.mp hw).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))

theorem grid_exact {D h p q : ℕ} {x : ℚ} {z : K}
    (hd : 2 ≤ D) (even : 2 ∣ D) (lt : h < q) (le : p ≤ q)
    (int : ∃ a : ℤ, x = a) (noise : Noise true D h q x z) :
    (∃ a : ℤ, z = (a : K)) ∧ ∃ b : ℤ, (x : K) - z = (2 : K)^p * b := by
  obtain ⟨u,l,eq,small,clear⟩ := noise
  rw [grid_zero hd lt small clear,add_zero] at eq
  have diff := sub_eq_iff_eq_add'.mpr eq
  constructor
  · obtain ⟨a,rfl⟩ := int
    refine ⟨a - (D : ℤ)^q*u, ?_⟩
    push_cast at eq ⊢
    exact (eq_sub_iff_add_eq.mpr eq.symm)
  · obtain ⟨v,hv⟩ := even
    refine ⟨2^(q-p)*(v : ℤ)^q*u, ?_⟩
    rw [diff,hv]
    push_cast
    rw [mul_pow,← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le le]

theorem target_power_bit {I ι : Type} [Fintype I] [DecidableEq I] [DecidableEq ι]
    (S : I → Finset ι) (t : I → ℕ) (n : ℕ) (x : Key (Axis (target S t).axis n)) :
    power (target S t).entries n x = 0 ∨ power (target S t).entries n x = 1 := by
  classical
  by_cases hx : ∀ j : Fin n, (target S t).entries (fun i => x i j) = 1
  · exact Or.inr (prod_eq_one fun j _ => hx j)
  obtain ⟨j,hj⟩ := not_forall.mp hx
  left
  unfold power
  apply prod_eq_zero (mem_univ j)
  simp only [target,labels] at hj ⊢
  split <;> simp_all

#print axioms grid_exact
#print axioms target_power_bit
end ATG.Lift
