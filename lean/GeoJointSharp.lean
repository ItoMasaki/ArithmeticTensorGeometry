import GeoJointExact

/-! A sharp margin for the six-edge comparison. The four singleton
constraints limit the mean payoff. The two competing balanced cuts
impose a second bound in terms of the total diagonal probability. -/
noncomputable section
namespace ATG.Geo.JointExample
open ATG.Partition ATG.Precision Finset Real

variable {p : Fin 6 → ℝ} {b : ℝ}

private theorem competing_rows (hp : p ∈ stdSimplex ℝ (Fin 6))
    (h : ∀ j, b ≤ rowSurplus (cutPayoff cuts S t S x 1) p j) :
    b ≤ entropyBits p + 3/2 ∧
    b ≤ entropyBits p + 3/2 + 21/2 * ((p 0 + p 1) - 16/21) := by
  have sum := hp.2
  have a := h ⟨{0},by decide⟩
  have c := h ⟨{1},by decide⟩
  have d := h ⟨{2},by decide⟩
  have e := h ⟨{3},by decide⟩
  have f := h ⟨{0,1},by decide⟩
  have g := h ⟨{0,3},by decide⟩
  simp +decide [rowSurplus,cutPayoff,Cross,S,t,x,Fin.sum_univ_succ,Matrix.cons_val]
    at sum a c d e f g
  constructor
  · linarith only [a,c,d,e,sum]
  · linarith only [f,g,sum]

private def slope : ℝ := log (32/5) / log 2

private theorem slope_bounds : 0 ≤ slope ∧ slope ≤ 21/2 := by
  have pos := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨div_nonneg (log_pos (by norm_num)).le pos.le,?_⟩
  have lt := log_lt_log (by norm_num : (0:ℝ) < 32/5) (by norm_num : (32:ℝ)/5 < 2^3)
  rw [log_pow] at lt
  norm_num at lt
  exact (div_le_iff₀ pos).mpr (by linarith only [lt,pos])

private theorem diagonal_entropy (hp : p ∈ stdSimplex ℝ (Fin 6)) :
    entropyBits p + (p 0 + p 1) * slope ≤ log (84/5) / log 2 := by
  have pow : (2:ℝ)^slope = 32/5 := by
    rw [rpow_def_of_pos (by norm_num),slope,mul_div_cancel₀ _ (log_pos (by norm_num)).ne',
      exp_log (by norm_num)]
  have e := entropy_bits_le ![slope,slope,0,0,0,0] hp
  norm_num [Fin.sum_univ_succ,Matrix.cons_val,pow] at e
  rw [add_mul]
  exact e

/-- The best uniform margin is attained by splitting probability
16/21 between the diagonals and 5/21 among the four sides. -/
theorem sharp_margin (b : ℝ) :
    (∀ P : Cuts (Fin 4), width P.w univ * b ≤
      P.quoteSupply S x 1 - ∑ i, (t i : ℝ) * width P.w (S i)) ↔
      b ≤ entropyBits optimal + 3/2 := by
  rw [four_joint_threshold_iff]
  refine ⟨?_,fun h => ⟨optimal,optimal_mem,fun j => h.trans (optimal_rows j)⟩⟩
  rintro ⟨p,hp,h⟩
  obtain ⟨single,pair⟩ := competing_rows hp h
  have ent := diagonal_entropy hp
  rw [optimal_entropy]
  change b ≤ log (84/5) / log 2 - 16/21 * slope + 3/2
  rcases le_total (16/21) (p 0 + p 1) with large|small
  · linarith only [single,ent,mul_le_mul_of_nonneg_right large slope_bounds.1]
  · linarith only [pair,ent,mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr slope_bounds.2)]

#print axioms sharp_margin
end ATG.Geo.JointExample
