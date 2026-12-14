import LiftFlatten

/-! An ordinary error budget for repeating one accurate block. The
cutoff retains at most b / D error positions in each word. -/
namespace ATG.Lift
open ATG.ModOrder ATG.Precision

variable {n c D : ℕ}

private theorem rate (hn : 0 < n) (hD : 0 < D) (b : ℕ) :
    (2:ℝ)^b * 2^b * (((2:ℝ)^((c+2)*D*n))⁻¹)^(b/D+1) ≤ ((2:ℝ)^(c*(n*b)))⁻¹ := by
  rw [inv_pow, ← pow_mul, ← pow_add, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have cover : b ≤ D*(b/D+1) := by
    rw [mul_add,mul_one,mul_comm D]
    exact (Nat.lt_div_mul_add (a := b) hD).le
  calc
    b+b+c*(n*b) ≤ (c+2)*n*b := by nlinarith only [Nat.mul_le_mul_right b hn]
    _ ≤ (c+2)*n*(D*(b/D+1)) := Nat.mul_le_mul_left _ cover
    _ = _ := by ring

variable {ι K : Type} [RCLike K] {A : ι → Type}

theorem retained_error {X : Tensor A} {Z N : Data K (Axis A n)}
    (hn : 0 < n) (hD : 0 < D) (eq : ∀ x, (power X n x : K) = Z x + N x)
    (hz : ∀ x, ‖Z x‖ ≤ 2) (small : ∀ x, ‖N x‖ ≤ ((2:ℝ)^((c+2)*D*n))⁻¹)
    (b : ℕ) (x : Key (Axis A (n*b))) :
    ‖(power X (n*b) x : K) - retained (fun j => Z (fun i => chunk A n b x i j))
      (fun j => N (fun i => chunk A n b x i j)) (b / D + 1)‖ ≤ ((2:ℝ)^(c*(n*b)))⁻¹ := by
  let u (j : Fin b) : Key (Axis A n) := fun i => chunk A n b x i j
  have split : (power X (n*b) x : K) = ∏ j, (Z (u j) + N (u j)) := by
    rw [← power_chunk X n b x, power, Rat.cast_prod]
    exact Finset.prod_congr rfl fun j _ => eq (u j)
  rw [split, expand _ _ (b/D+1), add_sub_cancel_left]
  refine le_trans (discarded_bound _ _ _ (by norm_num : (1:ℝ) ≤ 2) (by positivity)
    ?_ (fun j => hz (u j)) (fun j => small (u j))) (rate hn hD b)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

#print axioms retained_error
end ATG.Lift
