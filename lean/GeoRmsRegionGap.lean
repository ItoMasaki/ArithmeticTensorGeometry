import GeoGramExamples

/-! The product constraints admit a profile whose normalized Clifford
margin is below five. Its Gram determinant is negative. -/
noncomputable section
namespace ATG.Geo.Clifford
open ATG.Precision Finset Real

def regionWitness : Cuts (Fin 4) where
  w L := if L = {1} ∨ L = {3} then 3 else if L = {0,1} ∨ L = {0,3} then 2 else 0
  nn L := by split_ifs <;> norm_num
  proper L no := by
    have h : L ≠ {1} ∧ L ≠ {3} ∧ L ≠ {0,1} ∧ L ≠ {0,3} := by
      repeat' apply And.intro
      all_goals rintro rfl; exact no (by unfold Cross; decide)
    simp [h.1,h.2.1,h.2.2.1,h.2.2.2]

private theorem witness_profile : Profile regionWitness (Equiv.refl _) 0 3 0 3 2 0 2 := by
  simpa +decide [quadMass,regionWitness] using quad_profile regionWitness (Equiv.refl _)

theorem regionWitness_admissible : RegionAdmissible regionWitness := by
  intro z
  fin_cases z <;> simp +decide [orderCuts,Matrix.cons_val,quadMass,regionWitness,
    cut0,cut1,cut2,cut3,cut01,cut02,cut03]
  norm_num

theorem regionWitness_gram_det : (distanceGram (cutDistance regionWitness)).det = -6400 := by
  obtain ⟨_,a,b,c,d,e,f⟩ := witness_profile
  simp only [Equiv.refl_apply] at a b c d e f
  rw [distanceGram_det_six (cutDistance_data regionWitness)]
  norm_num [cutDistance,a,b,c,d,e,f]

theorem regionWitness_not_psd : ¬ (distanceGram (cutDistance regionWitness)).PosSemidef := by
  rw [cut_gram_iff,regionWitness_gram_det]
  norm_num

/-- The two inactive branches together cost less than one additional side.
Squaring gives the half-bit comparison from 25 < 32. -/
private theorem menu_bits : log (4 * (2:ℝ) ^ (517:ℝ) + 2) / log 2 < 517 + 5/2 := by
  have scale : 2 ≤ (2:ℝ) ^ (517:ℝ) := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ) ≤ 517)
  have small := log_lt_log (by norm_num : (0:ℝ) < 5^2) (by norm_num : (5:ℝ)^2 < 2^5)
  rw [log_pow,log_pow] at small
  norm_num at small
  have le := log_le_log (by positivity : (0:ℝ) < 4 * (2:ℝ) ^ (517:ℝ) + 2)
    (show 4 * (2:ℝ) ^ (517:ℝ) + 2 ≤ 5 * 2 ^ (517:ℝ) by linarith only [scale])
  rw [log_mul (by norm_num) (by positivity),log_rpow (by norm_num : (0:ℝ) < 2)] at le
  rw [div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  refine lt_of_le_of_lt le ?_
  rw [add_mul,add_comm (log 5),add_lt_add_iff_left,div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),
    mul_comm (log 5)]
  exact small

theorem regionWitness_gap :
    regionWitness.quoteSupply S x 1 - (∑ i, (t i : ℝ) * width regionWitness.w (S i)) <
      5 * width regionWitness.w univ := by
  obtain ⟨total,a,b,c,d,e,f⟩ := witness_profile
  norm_num at total a b c d e f
  have demand : ∑ i, (t i : ℝ) * width regionWitness.w (S i) = 5156 := by
    simp +decide [Fin.sum_univ_succ,t,S,Matrix.cons_val,a,b,c,d,e,f]
    norm_num
  have mass : (∑ i, (2:ℝ) ^ ((x i : ℝ) * width regionWitness.w (S i) / 10)) =
      4 * 2 ^ (517:ℝ) + 2 := by
    simp +decide [Fin.sum_univ_succ,x,S,Matrix.cons_val,a,b,c,d,e,f]
    rw [show (1034:ℝ) * 5 / 10 = 517 by norm_num]
    ring
  rw [demand,Cuts.quoteSupply,total,sumPrice,if_neg (by norm_num : (10:ℝ) ≠ 0),mass,Nat.cast_one]
  linarith only [menu_bits]

theorem region_below_five : ∃ P : Cuts (Fin 4), RegionAdmissible P ∧ 0 < width P.w univ ∧
    P.quoteSupply S x 1 - (∑ i, (t i : ℝ) * width P.w (S i)) < 5 * width P.w univ :=
  ⟨regionWitness,regionWitness_admissible,by rw [witness_profile.total]; norm_num,regionWitness_gap⟩

#print axioms regionWitness_admissible
#print axioms regionWitness_gram_det
#print axioms regionWitness_not_psd
#print axioms regionWitness_gap
#print axioms region_below_five
end ATG.Geo.Clifford
