import TwoSite
import Mathlib.Analysis.Asymptotics.Defs

/-! A direct two-terminal diagonal estimate. The functional in this module
is distance times log rank. No spectral preparation axioms are needed. -/
noncomputable section
namespace ATG.Flux
open Real ATG.Dyadic ATG.Modular Asymptotics Filter Finset

private theorem penalty_quarter : penalty (1/4) ≤ 1 := by
  have hs : 1/2 ≤ √(1-(1/4:ℝ)^2) := Real.le_sqrt_of_sq_le (by norm_num)
  have ht : (1/4:ℝ)/√(1-(1/4:ℝ)^2) ≤ 1 := by
    rw [div_le_one (by linarith : 0 < √(1-(1/4:ℝ)^2))]
    linarith
  exact (div_le_one (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    (log_le_log (by positivity) (by linarith))

theorem denominator_loss {r b q s : ℕ} (hq : 2 ≤ q)
    (bound : rankBound r b q (1/4) ≤ s) :
    (r:ℝ) ≤ (2+(b:ℝ))^2 * s := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have pos : (0:ℝ) < q := by linarith
  have h := (div_le_iff₀ (show (0:ℝ) < q+b by positivity)).mp (le_max_right _ _ |>.trans bound)
  have h₁ : (q:ℝ)*r ≤ 4*(q+(b:ℝ))*s := by
    have hn : (q:ℝ)/2 ≤ q-penalty (1/4) := by linarith [penalty_quarter]
    linarith only [h, mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) r),
      mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) r)]
  have h₂ : 4*(q+(b:ℝ)) ≤ (q:ℝ)*(2+(b:ℝ))^2 := by
    linarith only [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ q by linarith)
      (Nat.cast_nonneg (α := ℝ) b), mul_nonneg pos.le (sq_nonneg (b:ℝ))]
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

theorem finite_rank_flux {r b q : ℕ} (A H : Matrix (Fin r) (Fin r) ℤ)
    (hr : 0 < r) (hq : 2 ≤ q) {D : ℝ} (hd : 0 ≤ D)
    (err : energy (1 - perturbed A H b q) ≤ (1/4:ℝ)^2 * r) :
    max 0 (logRank D r - logRank D (scaled A b).rank) ≤
      (2*D / log 2) * log (2+(b:ℝ)) := by
  have hb := identity_bound A H b q (by omega) (1/4) (by norm_num) (by norm_num)
    (by simpa using err)
  rw [Fintype.card_fin] at hb
  have h := denominator_loss hq hb
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hs : 0 < ((scaled A b).rank : ℝ) :=
    pos_of_mul_pos_right (hr'.trans_le h) (sq_nonneg _)
  have hl := log_le_log hr' h
  rw [log_mul (by positivity) hs.ne', log_pow] at hl
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have hlog := log_nonneg (show 1 ≤ (2:ℝ)+b by linarith [(Nat.cast_nonneg (α := ℝ) b)])
  refine max_le (by positivity) ?_
  unfold logRank
  rw [← mul_sub, ← sub_div, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
  push_cast at hl
  linarith only [mul_le_mul_of_nonneg_left hl hd]

#print axioms finite_rank_flux

private theorem tiny {r : ℕ} (E : Matrix (Fin r) (Fin r) ℝ) (hr : 0 < r)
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

/-- A two-terminal shared label of dimension r has normalized line flux
D log₂ r. Allow any growing scale, subexponential denominator exponent
and arbitrary grid error with q ≥ 2. -/
theorem line_flux {r b q N : ℕ → ℕ}
    (A H : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ) {D : ℝ} (hd : 0 ≤ D)
    (grow : Tendsto N atTop atTop) (dims : ∀ i, 0 < r i)
    (grid : ∀ᶠ i in atTop, 2 ≤ q i)
    (size : (fun i => log (r i)) =O[atTop] (fun i => (N i:ℝ)))
    (den : (fun i => log (2+(b i:ℝ))) =o[atTop] (fun i => (N i:ℝ)))
    (small : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, ∀ j k,
      |((1 : Matrix (Fin (r i)) (Fin (r i)) ℝ) - perturbed (A i) (H i) (b i) (q i)) j k|
        ≤ exp (-c * N i)) :
    (fun i => max 0 (logRank D (r i) - logRank D (scaled (A i) (b i)).rank))
      =o[atTop] (fun i => (N i:ℝ)) := by
  obtain ⟨K,hK,hsize⟩ := size.exists_pos
  refine IsBigO.trans_isLittleO (IsBigO.of_bound' ?_) (den.const_mul_left (2*D / log 2))
  filter_upwards [grid, hsize.bound, small (K+4) (by positivity),
    grow.eventually (eventually_ge_atTop 1)] with i hq hr hs hn
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
  refine le_trans (finite_rank_flux (A i) (H i) (dims i) hq hd ?_) (le_abs_self _)
  apply tiny _ (dims i)
  intro j k
  apply (hs j k).trans
  have hp : (0:ℝ) < r i := by exact_mod_cast dims i
  have hn' : (1:ℝ) ≤ N i := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N i))] at hr
  rw [← log_le_log_iff (exp_pos _) (by positivity : (0:ℝ) < (1/4:ℝ)/r i),
    log_exp, log_div (by norm_num) hp.ne', one_div, log_inv]
  linarith only [(le_abs_self _).trans hr, hn',
    log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

#print axioms line_flux

/-- Ordinary high-precision errors already force full rank when every
entry of the residual is at most 1/(2r) in absolute value. -/
theorem no_grid {r : ℕ} (hr : 0 < r) (B : Matrix (Fin r) (Fin r) ℝ)
    (small : ∀ i j, |((1 : Matrix (Fin r) (Fin r) ℝ)-B) i j| ≤ (1/2:ℝ)/r) :
    B.rank = r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h : energy (1-B) ≤ (1/2:ℝ)^2 := by
    apply le_trans (b := ∑ _ : Fin r, ∑ _ : Fin r, ((1/2:ℝ)/r)^2)
    · exact sum_le_sum fun j _ => sum_le_sum fun i _ =>
        by simpa using pow_le_pow_left₀ (abs_nonneg _) (small i j) 2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← sq, div_pow, mul_div_cancel₀ _ (by positivity)]
  have lo := rank_loss B
  have hi := Matrix.rank_le_card_width B
  rw [Fintype.card_fin] at hi lo
  refine le_antisymm hi (Nat.le_of_lt_succ ?_)
  have lt : (r:ℝ) < B.rank + 1 := by linarith
  exact_mod_cast lt

#print axioms no_grid
end ATG.Flux
