import GeoJointData
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A common supply distribution pays one entropy term. The exact
gap from the log-sum is the relative entropy of the distribution with
respect to the Gibbs weights. Zero-probability branches are allowed. -/
noncomputable section
namespace ATG.Geo
open Real Finset

variable {I J : Type} [Fintype I] [Fintype J]

theorem simplex_mix {w : J → ℝ} {p : J → I → ℝ} (hw : w ∈ stdSimplex ℝ J)
    (hp : ∀ j, p j ∈ stdSimplex ℝ I) :
    (fun i => ∑ j, w j * p j i) ∈ stdSimplex ℝ I := by
  refine ⟨fun i => sum_nonneg fun j _ => mul_nonneg (hw.1 j) ((hp j).1 i), ?_⟩
  rw [sum_comm]
  simp only [← mul_sum, fun j => (hp j).2, mul_one, hw.2]

/-- The entropy of a mixture covers the weighted entropies of its
components. -/
theorem entropyBits_mix {w : J → ℝ} {p : J → I → ℝ} (hw : w ∈ stdSimplex ℝ J)
    (hp : ∀ j, p j ∈ stdSimplex ℝ I) :
    (∑ j, w j * entropyBits (p j)) ≤ entropyBits (fun i => ∑ j, w j * p j i) := by
  have eq (u : I → ℝ) : entropyBits u = (∑ i, negMulLog (u i)) / log 2 := by
    simp only [entropyBits, negMulLog_eq_neg, sum_neg_distrib]
  simp_rw [eq, ← mul_div_assoc, mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (log_pos (by norm_num : (1:ℝ) < 2)).le)
  refine sum_le_sum fun i _ => ?_
  simpa only [smul_eq_mul] using
    concaveOn_negMulLog.le_map_sum (p := fun j => p j i) (fun j _ => hw.1 j) hw.2
      (fun j _ => (hp j).1 i)

variable [Nonempty I]

private theorem partition_pos (v : I → ℝ) : 0 < ∑ i, (2:ℝ)^v i :=
  sum_pos (fun _ _ => rpow_pos_of_pos (by norm_num) _) univ_nonempty

theorem gibbs_bits_pos (v : I → ℝ) (i : I) : 0 < gibbsBits v i :=
  div_pos (rpow_pos_of_pos (by norm_num) _) (partition_pos v)

theorem gibbs_bits_mem (v : I → ℝ) : gibbsBits v ∈ stdSimplex ℝ I := by
  refine ⟨fun i => (gibbs_bits_pos v i).le, ?_⟩
  unfold gibbsBits
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ (partition_pos v).ne']

theorem entropy_bits_gap (v : I → ℝ) {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I) :
    (log (∑ i, (2:ℝ)^v i) / log 2 - (entropyBits p + ∑ i, p i * v i)) * log 2 =
      ∑ i, p i * (log (p i) - log (gibbsBits v i)) := by
  have nz := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have lg (i) : log (gibbsBits v i) = v i * log 2 - log (∑ l, (2:ℝ)^v l) := by
    rw [gibbsBits, log_div (by positivity) (partition_pos v).ne', log_rpow (by norm_num : (0:ℝ) < 2)]
  rw [entropyBits, sub_mul, add_mul, div_mul_cancel₀ _ nz, div_mul_cancel₀ _ nz]
  simp only [lg, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, hp.2]
  ring

private theorem entropy_step {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * (log p - log q) := by
  rcases hp.eq_or_lt with h|h
  · simp [← h,hq.le]
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq h)) h.le
  rw [log_div hq.ne' h.ne', mul_sub p (q / p), mul_div_cancel₀ _ h.ne'] at b
  linarith only [b]

theorem entropy_bits_le (v : I → ℝ) {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I) :
    entropyBits p + ∑ i, p i * v i ≤ log (∑ i, (2:ℝ)^v i) / log 2 := by
  have h := sum_le_sum (s := univ) fun i _ => entropy_step (hp.1 i) (gibbs_bits_pos v i)
  rw [sum_sub_distrib, hp.2, (gibbs_bits_mem v).2, sub_self, ← entropy_bits_gap v hp] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (log_pos (by norm_num : (1:ℝ) < 2)))

theorem gibbs_bits_eq (v : I → ℝ) :
    entropyBits (gibbsBits v) + ∑ i, gibbsBits v i * v i =
      log (∑ i, (2:ℝ)^v i) / log 2 := by
  have h := entropy_bits_gap v (gibbs_bits_mem v)
  simp only [sub_self, mul_zero, sum_const_zero] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (log_pos (by norm_num : (1:ℝ) < 2)).ne')).symm

#print axioms simplex_mix
#print axioms entropyBits_mix
#print axioms gibbs_bits_pos
#print axioms gibbs_bits_mem
#print axioms entropy_bits_gap
#print axioms entropy_bits_le
#print axioms gibbs_bits_eq
end ATG.Geo
