import FluxRank
import Radix

/-! A signed identity minor gives a rank lower bound at high precision.
For a divisible error the multiplicative loss is linear in the exponent
of the denominator, uniformly for integer bases D ≥ 2 and q ≥ 1. -/
noncomputable section
namespace ATG.Flux
open Real ATG.Dyadic Matrix Finset

private theorem half_penalty : penalty (1/4) ≤ 1/2 := by
  have hs : 3/4 ≤ √(1-(1/4:ℝ)^2) := Real.le_sqrt_of_sq_le (by norm_num)
  have ht : (1/4:ℝ)/√(1-(1/4:ℝ)^2) ≤ 1/3 := by
    rw [div_le_iff₀ (by linarith : 0 < √(1-(1/4:ℝ)^2))]
    linarith
  have aux := log_le_log (by norm_num : (0:ℝ) < (4/3:ℝ)^2)
    (by norm_num : (4/3:ℝ)^2 ≤ 2)
  rw [log_pow] at aux
  norm_num at aux
  unfold penalty
  rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  exact (log_le_log (by positivity) (show 1+(1/4:ℝ)/√(1-(1/4:ℝ)^2) ≤ 4/3 by linarith)).trans
    (by linarith)

theorem linear_denominator_loss {r b q s : ℕ} (hq : 1 ≤ q)
    (bound : rankBound r b q (1/4) ≤ s) :
    (r:ℝ) ≤ (4 * (2+(b:ℝ))) * s := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have pos : (0:ℝ) < q := by linarith
  have h := (div_le_iff₀ (show (0:ℝ) < q+b by positivity)).mp (le_max_right _ _ |>.trans bound)
  have h₁ : (q:ℝ)*r ≤ 4*(q+(b:ℝ))*s := by
    have hn : (q:ℝ)/2 ≤ q-penalty (1/4) := by linarith [half_penalty]
    linarith only [h, mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) r),
      mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) r)]
  have h₂ : 4*(q+(b:ℝ)) ≤ (q:ℝ)*(4*(2+(b:ℝ))) := by
    linarith only [mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) b),pos]
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

variable {X Y : Type} {r : ℕ} (M : Matrix X Y ℤ)
  (rows : Fin r → X) (cols : Fin r → Y) (sign : Fin r → ℤ)

private def adjust {R : Type} [Ring R] (Z : Matrix X Y R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => (sign i : R) * Z (rows i) (cols j)

private theorem adjust_err (hs : ∀ i, sign i = 1 ∨ sign i = -1)
    (hm : ∀ i j, sign i * M (rows i) (cols j) = if i = j then 1 else 0)
    (Z : Matrix X Y ℝ) {e : ℝ}
    (err : ∀ x y, |(M x y : ℝ) - Z x y| ≤ e) (i j : Fin r) :
    |((1 : Matrix (Fin r) (Fin r) ℝ)-adjust rows cols sign Z) i j| ≤ e := by
  have hid : (1 : Matrix (Fin r) (Fin r) ℝ) i j =
      (sign i : ℝ) * M (rows i) (cols j) := by
    rw [one_apply, ← Int.cast_mul, hm]
    simp
  have one : |(sign i : ℝ)| = 1 := by rcases hs i with p|p <;> simp [p]
  rw [sub_apply,hid,adjust, of_apply,← mul_sub,abs_mul,one,one_mul]
  exact err _ _

private theorem adjust_scaled (D : ℕ) (A : Matrix X Y ℤ) (b : ℕ) :
    Radix.scaled D (adjust rows cols sign A) b = adjust rows cols sign (Radix.scaled D A b) := by
  ext i j
  simp [Radix.scaled,realM,adjust]
  ring

private theorem adjust_perturbed (D : ℕ) (A H : Matrix X Y ℤ) (b q : ℕ) :
    Radix.perturbed D (adjust rows cols sign A) (adjust rows cols sign H) b q =
      adjust rows cols sign (Radix.perturbed D A H b q) := by
  rw [Radix.perturbed,Radix.perturbed,adjust_scaled]
  ext i j
  simp [realM,adjust]
  ring

private theorem tiny_minor (E : Matrix (Fin r) (Fin r) ℝ) (hr : 0 < r)
    (small : ∀ i j, |E i j| ≤ (1/4:ℝ)/r) : energy E ≤ (1/4:ℝ)^2 * r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  apply le_trans (b := ∑ _ : Fin r, ∑ _ : Fin r, ((1/4:ℝ)/r)^2)
  · exact sum_le_sum fun j _ => sum_le_sum fun i _ =>
      by simpa using pow_le_pow_left₀ (abs_nonneg _) (small i j) 2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₀ : (0:ℝ) < r := by exact_mod_cast hr
  apply le_trans (b := (1/4:ℝ)^2)
  · rw [← mul_assoc, ← sq, div_pow, mul_div_cancel₀ _ (by positivity)]
  · exact le_mul_of_one_le_right (by positivity) hr'

variable [Fintype X] [Fintype Y]

private theorem adjust_rank (Z : Matrix X Y ℝ) :
    (adjust rows cols sign Z).rank ≤ Z.rank := by
  have eq : adjust rows cols sign Z =
      diagonal (fun i => (sign i : ℝ)) * Z.submatrix rows cols := by
    ext i j
    rw [diagonal_mul]
    rfl
  rw [eq]
  exact (rank_mul_le_right _ _).trans (subrank _ _ _)

theorem signed_rank (hr : 0 < r) (hs : ∀ i, sign i = 1 ∨ sign i = -1)
    (hm : ∀ i j, sign i * M (rows i) (cols j) = if i = j then 1 else 0)
    (Z : Matrix X Y ℝ) (err : ∀ x y, |(M x y : ℝ) - Z x y| ≤ (1/2:ℝ)/r) :
    r ≤ Z.rank := by
  have eq := no_grid hr _ (adjust_err M rows cols sign hs hm Z err)
  exact eq.symm.trans_le (adjust_rank rows cols sign Z)

theorem signed_grid_rank (hr : 0 < r) (hs : ∀ i, sign i = 1 ∨ sign i = -1)
    (hm : ∀ i j, sign i * M (rows i) (cols j) = if i = j then 1 else 0)
    {b q : ℕ} (D : ℕ) (hD : 2 ≤ D) (A H : Matrix X Y ℤ) (hq : 1 ≤ q)
    (err : ∀ x y, |(M x y : ℝ) - Radix.perturbed D A H b q x y| ≤ (1/4:ℝ)/r) :
    (r:ℝ) ≤ (4 * (2+(b:ℝ))) * (Radix.scaled D A b).rank := by
  have small := tiny_minor _ hr (adjust_err M rows cols sign hs hm _ err)
  rw [← adjust_perturbed] at small
  have hb := Radix.identity_bound D hD (adjust rows cols sign A) (adjust rows cols sign H)
    b q hq (1/4) (by norm_num) (by norm_num) (by simpa using small)
  rw [Fintype.card_fin,adjust_scaled] at hb
  exact linear_denominator_loss hq (hb.trans (Nat.cast_le.mpr (adjust_rank rows cols sign _)))

#print axioms linear_denominator_loss
#print axioms signed_rank
#print axioms signed_grid_rank
end ATG.Flux
