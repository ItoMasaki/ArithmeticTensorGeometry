import LiftRadixBuild
import Mathlib.Analysis.SpecificLimits.Normed

/-! At fixed depth and number of parties, a linear number of digits
absorbs the full tree's roundoff, even counting partial histories. -/
noncomputable section
namespace ATG.Radix
open Filter

variable {D b w : ℕ} {τ : ℝ}

theorem width (hd : 2 ≤ D) (L n : ℕ) :
    ∀ᶠ b : ℕ in atTop, 1 + (((L*b)^n : ℕ) : ℝ) ≤ (D : ℝ)^b := by
  have h : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have a := tendsto_pow_const_div_const_pow_of_one_lt 0 h
  have c := (tendsto_pow_const_div_const_pow_of_one_lt n h).const_mul ((L : ℝ)^n)
  have lim := a.add c
  rw [mul_zero,add_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with b hb
  simp only [pow_zero,← mul_div_assoc,← add_div] at hb
  push_cast
  rw [mul_pow]
  exact (div_lt_one (pow_pos (lt_trans zero_lt_one h) b)).mp hb |>.le

theorem treeBound (hd : 2 ≤ D) (hw : 1 + (w : ℝ) ≤ (D : ℝ)^b) (ht : 0 ≤ τ)
    (g : ℕ) :
    total b w g τ ≤ (D : ℝ)^((3*(g+1))*b) * τ := by
  have two : (2 : ℝ) ≤ D := by exact_mod_cast hd
  have pos : (0 : ℝ) < D := by linarith
  have one : (1 : ℝ) ≤ D := by linarith
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) two b
  have step (j : ℕ) (x : ℝ) (hx : 0 ≤ x) (le : x ≤ (D : ℝ)^((3*j)*b)*τ) :
      0 ≤ 2^b * (2^b * (τ + w*x)) ∧
      2^b * (2^b * (τ + w*x)) ≤ (D : ℝ)^((3*(j+1))*b)*τ := by
    have hold : τ ≤ (D : ℝ)^((3*j)*b)*τ :=
      le_mul_of_one_le_left ht (one_le_pow₀ one)
    refine ⟨by positivity,?_⟩
    have plus := add_le_add hold (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg w))
    rw [← one_add_mul] at plus
    have grow := plus.trans (mul_le_mul_of_nonneg_right hw (by positivity))
    refine (mul_le_mul a (mul_le_mul a grow (by positivity) (by positivity))
      (by positivity) (by positivity)).trans ?_
    rw [show 3*(j+1)*b = b+(b+(b+3*j*b)) by ring,pow_add,pow_add,pow_add]
    exact le_of_eq (by ring)
  have bound : 0 ≤ rate b w τ g ∧ rate b w τ g ≤ (D : ℝ)^((3*g)*b)*τ := by
    induction g with
    | zero => simp [rate,ht]
    | succ g ih => exact step g _ ih.1 ih.2
  exact (le_mul_of_one_le_left (by unfold total; have := bound.1; positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b))).trans (step g _ bound.1 bound.2).2

/-- L bounds the positive pre-rounding amplification, independently of m.
C is the desired final rate. The two error sources have separate budgets. -/
theorem linearPrecision (hd : 2 ≤ D) (L C g n : ℕ) :
    let F := L + C + 3*(g+1)
    ∀ᶠ b : ℕ in atTop, ∀ (K E : ℝ), 0 ≤ K → K ≤ (D : ℝ)^(L*b) →
      E ≤ ((D : ℝ)^((C+3*(g+1))*b))⁻¹ →
      total b ((F*b)^n) g (max E (K * ((D : ℝ)^(F*b))⁻¹)) ≤ ((D : ℝ)^(C*b))⁻¹ := by
  intro F
  have pos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  filter_upwards [width hd F n] with b hb
  intro K E hk hK hE
  have small : max E (K * ((D : ℝ)^(F*b))⁻¹) ≤ ((D : ℝ)^((C+3*(g+1))*b))⁻¹ := by
    refine max_le hE ((mul_le_mul_of_nonneg_right hK (by positivity)).trans ?_)
    rw [show F*b = L*b + (C+3*(g+1))*b by unfold F; ring,pow_add]
    exact le_of_eq (by field_simp)
  refine (treeBound hd hb (le_max_of_le_right (by positivity)) g).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans ?_)
  rw [add_mul C,pow_add]
  exact le_of_eq (by field_simp; ring)

#print axioms linearPrecision
end ATG.Radix
