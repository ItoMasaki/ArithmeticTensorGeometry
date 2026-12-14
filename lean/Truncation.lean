import TwoSite

/-! Separate finite estimates for the two truncations of a box expansion. -/
noncomputable section
namespace ATG.Modular
open Real Finset

/-- Absolute binomial tail after separating L from Y-L. -/
def tail (e : ℝ) (n m : ℕ) :=
  ∑ j ∈ range (n+1), if m ≤ j then e^j*(1+e)^(n-j)*(n.choose j : ℝ) else 0

theorem tail_bound {e : ℝ} (he : 0 ≤ e) (n m : ℕ) :
    tail e n m ≤ (1+3*e)^n / (2:ℝ)^m := by
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^m), mul_comm, tail, mul_sum,
    show 1+3*e = 2*e+(1+e) by ring, add_pow]
  refine sum_le_sum fun j _ => ?_
  split
  · next h =>
      rw [mul_pow, mul_assoc, mul_assoc]
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (by positivity)
  · rw [mul_zero]; positivity

theorem tail_rate {e a : ℝ} (he : 0 ≤ e) (ha : alpha e < a)
    {n m : ℕ} (h : a*n ≤ m) :
    tail e n m ≤ Real.exp (-((a-alpha e)*log 2)*n) ∧ 0 < (a-alpha e)*log 2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨(tail_bound he n m).trans ?_, mul_pos (sub_pos.mpr ha) hp⟩
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
    log_div (by positivity) (by positivity), log_pow, log_pow]
  unfold alpha
  rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_right h hp.le]

/-- Once all n tile denominators are cleared, each G factor contributes
B+Q powers. All signed contraction coefficients are absorbed into c. -/
theorem discard_grid {ι : Type} (s : Finset ι) (g : ι → ℕ) (c : ι → ℤ)
    (D : ℤ) (B Q n k : ℕ) (high : ∀ i ∈ s, B*n+k ≤ (B+Q)*g i) :
    D^(B*n) * D^k ∣ ∑ i ∈ s, D^((B+Q)*g i) * c i := by
  rw [← pow_add]
  exact dvd_sum fun i hi => dvd_mul_of_dvd_left (pow_dvd_pow D (high i hi)) _

theorem grid_rate {B Q n j : ℕ} (hq : 0 < Q) {u : ℝ} (hu : beta B Q < u)
    (h : u*n ≤ j) :
    0 < u*(B+(Q:ℝ))-B ∧
    (u*(B+(Q:ℝ))-B)*n ≤ ((B:ℝ)+Q)*j-B*n := by
  have hp : (0:ℝ) < B+(Q:ℝ) := by positivity
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hp).mp hu),
    by linarith only [mul_le_mul_of_nonneg_left h hp.le]⟩

#print axioms tail_rate
#print axioms discard_grid
#print axioms grid_rate

/-- Every discarded term shares the same integral power even after summation.
The exponent beyond denominator clearing grows linearly with tile count. -/
theorem discard_at_rate {ι : Type} (s : Finset ι) (g : ι → ℕ) (c : ι → ℤ)
    (D : ℤ) {B Q : ℕ} (n : ℕ) (hq : 0 < Q) {u : ℝ} (hu : beta B Q < u)
    (high : ∀ i ∈ s, u*n ≤ g i) :
    D^(B*n) * D^⌈(u*(B+(Q:ℝ))-B)*n⌉₊ ∣ ∑ i ∈ s, D^((B+Q)*g i) * c i := by
  apply discard_grid
  intro i hi
  have h := (grid_rate hq hu (high i hi)).2
  rw [Nat.add_comm]
  have h₁ : B*n ≤ (B+Q)*g i := by
    have hpos := mul_nonneg (grid_rate hq hu (high i hi)).1.le (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast (show (B:ℝ)*n ≤ (B+(Q:ℝ))*g i by linarith)
  apply (Nat.le_sub_iff_add_le h₁).mp
  apply Nat.ceil_le.mpr
  push_cast [Nat.cast_sub h₁]
  exact h

#print axioms discard_at_rate
end ATG.Modular
