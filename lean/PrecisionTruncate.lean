import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-! The small-error truncation in the diagonal lifting argument.
At a fixed output coordinate each block can have a different entry. -/

noncomputable section
namespace ATG.Precision
open Finset

variable {F : Type*} [NormedField F] {b : ℕ} (A N : Fin b → F) (r : ℕ)

/-- A word uses the error at precisely the positions in s. -/
def word (s : Finset (Fin b)) : F :=
  (∏ i ∈ s, N i) * ∏ i ∈ univ \ s, A i

def retained : F :=
  ∑ s ∈ (univ : Finset (Fin b)).powerset with s.card < r, word A N s

def discarded : F :=
  ∑ s ∈ (univ : Finset (Fin b)).powerset with r ≤ s.card, word A N s

theorem expand : (∏ i, (A i + N i)) = retained A N r + discarded A N r := by
  simp_rw [add_comm (A _) (N _)]
  rw [Finset.prod_add]
  simpa only [not_lt, retained, discarded, word] using
    (sum_filter_add_sum_filter_not (univ : Finset (Fin b)).powerset
      (fun s => s.card < r) (word A N)).symm

private theorem prod_bound {f : Fin b → F} {B : ℝ} (hf : ∀ i, ‖f i‖ ≤ B)
    (s : Finset (Fin b)) : ‖∏ i ∈ s, f i‖ ≤ B ^ s.card := by
  rw [norm_prod, ← prod_const]
  exact prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hf i)

/-- The bound is uniform in all block entries, including real and complex
ones. It allows both an empty retained set and an empty discarded set. -/
theorem discarded_bound {B ε : ℝ} (hB : 1 ≤ B) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hA : ∀ i, ‖A i‖ ≤ B) (hN : ∀ i, ‖N i‖ ≤ ε) :
    ‖discarded A N r‖ ≤ (2:ℝ)^b * B^b * ε^r := by
  let D := (univ : Finset (Fin b)).powerset.filter (fun s => r ≤ s.card)
  have count : D.card ≤ 2^b := by
    simpa using card_filter_le (univ : Finset (Fin b)).powerset (fun s => r ≤ s.card)
  have one (s : Finset (Fin b)) (hs : s ∈ D) : ‖word A N s‖ ≤ B^b * ε^r := by
    rw [word, norm_mul, mul_comm]
    have rest : (univ \ s).card ≤ b := by simpa using card_le_univ (univ \ s)
    exact mul_le_mul ((prod_bound hA _).trans (pow_le_pow_right₀ hB rest))
      ((prod_bound hN s).trans (pow_le_pow_of_le_one he he' (mem_filter.mp hs).2))
      (norm_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)
  calc
    ‖discarded A N r‖ ≤ ∑ s ∈ D, ‖word A N s‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ D, B^b * ε^r := sum_le_sum one
    _ = (D.card : ℝ) * (B^b * ε^r) := by simp
    _ ≤ (2:ℝ)^b * B^b * ε^r := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg he _))

/-- For block log bounds u and -v and a cutoff at least δb, the resulting
error exponent is at most (1 + u - vδ)b. -/
theorem truncate_rate {u v δ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : δ*b ≤ (r:ℝ))
    (hA : ∀ i, ‖A i‖ ≤ (2:ℝ)^u) (hN : ∀ i, ‖N i‖ ≤ (2:ℝ)^(-v)) :
    ‖(∏ i, (A i + N i)) - retained A N r‖ ≤ (2:ℝ)^((1+u-v*δ)*b) := by
  rw [expand A N r, add_sub_cancel_left]
  apply (discarded_bound A N r (Real.one_le_rpow (by norm_num) hu)
    (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hv)) hA hN).trans
  have hp : (0:ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast 2 b, ← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [mul_le_mul_of_nonneg_left hr hv])

/-- If each error block expands into at most M coordinate terms, the
retained words use at most this many choices before realizing A factors. -/
theorem retained_count (b r M : ℕ) (hM : 1 ≤ M) :
    (∑ s ∈ (univ : Finset (Fin b)).powerset with s.card < r, M ^ s.card) ≤
      2^b * M^r := by
  let D := (univ : Finset (Fin b)).powerset.filter (fun s => s.card < r)
  have count : D.card ≤ 2^b := by
    simpa using card_filter_le (univ : Finset (Fin b)).powerset (fun s => s.card < r)
  calc
    ∑ s ∈ D, M ^ s.card ≤ ∑ _s ∈ D, M^r := by
      exact sum_le_sum fun s hs => pow_le_pow_right₀ hM (le_of_lt (mem_filter.mp hs).2)
    _ = D.card * M^r := by simp
    _ ≤ 2^b * M^r := Nat.mul_le_mul_right _ count

#print axioms retained_count
#print axioms expand
#print axioms discarded_bound
#print axioms truncate_rate
end ATG.Precision
