import GeoFourGap
import GeoRegionIndex
import GeoJointMix

/-! Move a small amount of probability from one pair of opposite
sides to the other. Each singleton still sees probability one half.
The entropy is bounded below by concavity. -/
noncomputable section
namespace ATG.Geo.Clifford
open ATG.Partition Finset Real

def sideBias (w : ℝ) : Fin 6 → ℝ := ![w,1/2-w,1/2-w,w,0,0]

private theorem side_mem {w : ℝ} (lo : 0 ≤ w) (hi : w ≤ 1/2) :
    sideBias w ∈ stdSimplex ℝ (Fin 6) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [sideBias,Matrix.cons_val] <;> linarith
  · simp [sideBias,Fin.sum_univ_succ,Matrix.cons_val]
    ring

private theorem side_entropy_base :
    entropyBits (sideBias (1/4)) = 2 ∧
    entropyBits (sideBias 0) = 1 ∧ entropyBits (sideBias (1/2)) = 1 := by
  have four : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  refine ⟨?_,?_,?_⟩ <;>
    rw [entropyBits,div_eq_iff (log_pos (by norm_num : (1:ℝ) < 2)).ne'] <;>
    simp [sideBias,Fin.sum_univ_succ,Matrix.cons_val,show (2:ℝ)⁻¹-4⁻¹=4⁻¹ by norm_num,
      one_div,log_inv,four] <;> ring

theorem side_bias_entropy {w : ℝ} (h : w = 59/240 ∨ w = 61/240) :
    sideBias w ∈ stdSimplex ℝ (Fin 6) ∧ 119/60 ≤ entropyBits (sideBias w) := by
  let v := 60*w - 59/4
  have ends : v = 0 ∨ v = 1/2 := by
    rcases h with rfl | rfl <;> norm_num [v]
  let q : Fin 2 → ℝ := ![59/60,1/60]
  let family : Fin 2 → Fin 6 → ℝ := ![sideBias (1/4),sideBias v]
  have hq : q ∈ stdSimplex ℝ (Fin 2) := by
    constructor
    · intro i
      fin_cases i <;> norm_num [q,Matrix.cons_val]
    · norm_num [q,Fin.sum_univ_two,Matrix.cons_val]
  have hf (j : Fin 2) : family j ∈ stdSimplex ℝ (Fin 6) := by
    fin_cases j
    · exact side_mem (by norm_num) (by norm_num)
    · change sideBias v ∈ _
      rcases ends with h|h <;> rw [h] <;> exact side_mem (by norm_num) (by norm_num)
  have mix : (fun i => ∑ j, q j * family j i) = sideBias w := by
    funext i
    fin_cases i <;> simp [q,family,sideBias,Fin.sum_univ_two,Matrix.cons_val,v] <;> ring
  have ent : entropyBits (sideBias v) = 1 := by
    rcases ends with h|h
    · rw [h,side_entropy_base.2.1]
    · rw [h,side_entropy_base.2.2]
  rw [← mix]
  refine ⟨simplex_mix hq hf, le_trans (le_of_eq ?_) (entropyBits_mix hq hf)⟩
  norm_num [q,family,Fin.sum_univ_two,Matrix.cons_val,side_entropy_base.1,ent]

#print axioms side_bias_entropy
end ATG.Geo.Clifford
