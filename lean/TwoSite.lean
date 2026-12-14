import Modular
import RobustRank

/-! Direct modular estimate for the two-site log-rank functional.
This route does not require a box comparison or a spectral family. -/
noncomputable section
namespace ATG.Modular
open Real ATG.Dyadic ATG.ErrorSpectrum

def alpha (e : ℝ) := log (1+3*e) / log 2
def beta (b q : ℕ) : ℝ := (b:ℝ)/(b+(q:ℝ))
def theta (e : ℝ) (b q : ℕ) := 1-alpha e-beta b q

theorem alpha_nonneg {e : ℝ} (he : 0 ≤ e) : 0 ≤ alpha e :=
  div_nonneg (log_nonneg (by linarith)) (log_pos (by norm_num)).le

private theorem penalty_le {e : ℝ} (he : 0 ≤ e) (ha : alpha e < 1) :
    penalty e + e^2 ≤ alpha e := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have h : 1+3*e < 2 := (log_lt_log_iff (by positivity) (by norm_num)).mp
    ((div_lt_one hp).mp ha)
  have hs : 1/2 ≤ Real.sqrt (1-e^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hu : e/Real.sqrt (1-e^2) ≤ 2*e := by
    rw [div_le_iff₀ (by linarith : 0 < Real.sqrt (1-e^2))]
    nlinarith
  have h₁ := log_le_log (show 0 < 1+e/Real.sqrt (1-e^2) by positivity)
    (show 1+e/Real.sqrt (1-e^2) ≤ 1+2*e by linarith)
  have h₂ := log_le_sub_one_of_pos (show 0 < (1+2*e)/(1+3*e) by positivity)
  rw [log_div (by positivity) (by positivity)] at h₂
  have h₃ : (1+2*e)/(1+3*e) ≤ 1-e/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 1+3*e)]
    nlinarith
  have h₄ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num))
    (sq_nonneg e)
  unfold penalty alpha
  rw [le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  nlinarith

theorem retained {e : ℝ} {b q : ℕ} (he : 0 ≤ e) (hq : 0 < q)
    (ht : 0 < theta e b q) (r : ℕ) :
    theta e b q * r ≤ rankBound r b q e := by
  have hb : 0 ≤ beta b q := by unfold beta; positivity
  unfold theta at ht
  have ha := penalty_le he (show alpha e < 1 by linarith)
  have hp : 0 ≤ penalty e := by
    unfold penalty
    exact div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))
      (log_pos (by norm_num)).le
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (b:ℝ)+q := by positivity
  have h : theta e b q * (b+(q:ℝ)) ≤ (1-e^2)*(q-penalty e) := by
    unfold theta beta
    rw [sub_mul, div_mul_cancel₀ _ hpos.ne']
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg q),
      mul_le_mul_of_nonneg_right hq' hp, mul_nonneg (sq_nonneg e) hp,
      mul_nonneg (alpha_nonneg he) (Nat.cast_nonneg b)]
  apply le_max_of_le_right
  rw [le_div_iff₀ (by positivity : (0:ℝ) < q + b)]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r)]

#print axioms retained

def logRank (distance : ℝ) (r : ℕ) := distance * (log r / log 2)

theorem log_rank_gap {r s : ℕ} {t a b D : ℝ} (hr : 0 < r) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : t+a+b = 1) (hd : 0 ≤ D)
    (h : t*r ≤ (s:ℝ)) :
    t * (logRank D r - logRank D s) ≤ D * entropy t a b := by
  have lh := log_le_log (by positivity) h
  rw [log_mul ht.ne' (by positivity)] at lh
  have la := mul_nonpos_of_nonneg_of_nonpos ha (log_nonpos ha (by linarith))
  have lb := mul_nonpos_of_nonneg_of_nonpos hb (log_nonpos hb (by linarith))
  have aux : t*(log r - log s) ≤ -(t*log t + a*log a + b*log b) := by
    linarith only [mul_le_mul_of_nonneg_left lh ht.le, la, lb]
  unfold logRank entropy
  rw [← mul_sub, ← sub_div, mul_left_comm, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right aux (log_pos (by norm_num)).le) hd

/-- Here w = D log₂ r. No excess K terms are needed for log-rank.
Identifying this functional with an abstract flat value is separate. -/
theorem two_site {m n : Type} [Fintype m] [Fintype n] {r t b q : ℕ}
    (Y : Matrix m n ℝ) (w : Blocks Y r t) (A H : Matrix m n ℤ)
    (hr : 0 < r) (hq : 0 < q) {e D : ℝ} (he : 0 ≤ e) (hlt : e < 1)
    (ht : 0 < theta e b q) (hd : 0 ≤ D)
    (herr : energy (Y - (scaled A b + (2:ℝ)^q • realM H)) ≤ e^2 * energy Y) :
    theta e b q * (logRank D r - logRank D (scaled A b).rank) ≤
      D * entropy (theta e b q) (alpha e) (beta b q) := by
  have lower := robust_cut_rank Y w A H b q hq e he hlt herr
  exact log_rank_gap hr ht (alpha_nonneg he) (by unfold beta; positivity)
    (by unfold theta; ring) hd ((retained he hq ht r).trans lower)

#print axioms two_site

theorem theta_pos_iff {e : ℝ} {b q : ℕ} (he : 0 ≤ e) (hq : 0 < q) :
    0 < theta e b q ↔ (1+3*e)^(b+q) < (2:ℝ)^q := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have hn : (0:ℝ) < b+(q:ℝ) := by positivity
  rw [← log_lt_log_iff (by positivity : 0 < (1+3*e)^(b+q)) (by positivity), log_pow, log_pow, Nat.cast_add]
  unfold theta alpha beta
  rw [sub_pos, div_lt_iff₀ hn, sub_mul, one_mul, div_mul_eq_mul_div,
    lt_sub_iff_add_lt, add_lt_add_iff_left, div_lt_iff₀ hp]
  ring_nf

#print axioms theta_pos_iff

/-- The strict boundary is excluded even though the ordinary error is < 1. -/
example : ¬ 0 < theta (1/3) 0 1 := by
  rw [theta_pos_iff (by norm_num) (by decide)]
  norm_num

/-- No rounding or denominator penalty in the integral, zero-norm-error case. -/
theorem integral_case {m n : Type} [Fintype m] [Fintype n] {r t q : ℕ}
    (Y : Matrix m n ℝ) (w : Blocks Y r t) (A H : Matrix m n ℤ)
    (hr : 0 < r) (hq : 0 < q) {D : ℝ} (hd : 0 ≤ D)
    (h : Y = scaled A 0 + (2:ℝ)^q • realM H) :
    logRank D r ≤ logRank D (scaled A 0).rank := by
  have ht : 0 < theta 0 0 q := by simp [theta, alpha, beta]
  have h₁ := two_site Y w A H hr hq le_rfl zero_lt_one ht hd (by simp [← h, energy])
  simpa [theta, alpha, beta, entropy, sub_nonpos] using h₁

#print axioms integral_case
end ATG.Modular
