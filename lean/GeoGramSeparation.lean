import GeoGramEqual
import GeoGramMinimum
import GeoJointNetwork
import GeoDualPrice

/-! On the six pairs, one demand bit per pair fits into branches of
eight bits. The optimal uniform margin over positive semidefinite pair
data is attained by the upper cut-width endpoint for six equal lengths.
Requiring the full Gaussian width strictly increases this margin. -/
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Real
open Clifford (S)

theorem gram_pair_comparison : target S (fun _ => 1) ≤ supply S (fun _ => 8) 1 := by
  refine route_labels (d := 8) id (by decide) (by decide) (fun _ => Subset.rfl)
    (fun _ => rfl) ?_
  norm_num

private theorem pair_margin_eq (P : Cuts (Fin 4)) (pos : 0 < width P.w univ) :
    P.quoteSupply S (fun _ => 8) 1 - (∑ i, (1:ℝ) * width P.w (S i)) =
      width P.w univ * (1 + log (∑ i, (2:ℝ) ^
        ((8 * width P.w (S i) - ∑ j, width P.w (S j)) / width P.w univ)) / log 2) := by
  rw [Cuts.quoteSupply,add_comm (sumPrice _ _ _),add_sub_assoc,sub_eq_add_neg,
    sumPrice_add_eq pos]
  simp only [Nat.cast_one,one_mul,Nat.cast_ofNat,dualMass,← sub_eq_add_neg,mul_add,mul_one]

private theorem pair_mass_lower (v : Fin 6 → ℝ) (h : 6 ≤ ∑ i, v i) :
    12 ≤ ∑ i, (2:ℝ) ^ v i := by
  have lp := log_pos (by norm_num : (1:ℝ) < 2)
  calc
    _ ≤ ∑ i, (log 2 * v i - log 2 + 1) * 2 := by
      rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← mul_sum]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [mul_le_mul_of_nonneg_left h lp.le]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
      rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      conv_lhs => rhs; rw [← exp_log (by norm_num : (0:ℝ) < 2)]
      rw [← exp_add,sub_add_cancel]

/-- The lower bound already holds before imposing the Gram condition. -/
theorem gram_pair_cut_bound (P : Cuts (Fin 4)) :
    width P.w univ * (1 + log 12 / log 2) ≤
      P.quoteSupply S (fun _ => 8) 1 - ∑ i, (1:ℝ) * width P.w (S i) := by
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with zero|pos
  · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  rw [pair_margin_eq P pos]
  refine mul_le_mul_of_nonneg_left (add_le_add_left
    (div_le_div_of_nonneg_right (log_le_log (by norm_num) (pair_mass_lower _ ?_))
      (log_pos (by norm_num : (1:ℝ) < 2)).le) _) pos.le
  rw [← sum_div,le_div_iff₀ pos,sum_sub_distrib,← mul_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [three_width_le_pairs P]

theorem gram_pair_strict_bound :
    ∃ b : ℝ, 1 + log 12 / log 2 < b ∧ ∀ P : Cuts (Fin 4), GramFull P →
      width P.w univ * b ≤
        P.quoteSupply S (fun _ => 8) 1 - ∑ i, (1:ℝ) * width P.w (S i) := by
  obtain ⟨P,full,one,least⟩ :=
    gram_margin_min S (fun _ => 1) S (fun _ => 8) 1 (by decide) (by decide)
  refine ⟨P.quoteSupply S (fun _ => 8) 1 - ∑ i, (1:ℝ) * width P.w (S i),?_,?_⟩
  · have h := gram_equal_strict_demand P full one 8 1 (by norm_num) (by norm_num)
    rw [show (8:ℝ)/2 - 3*1 = 1 by norm_num,rpow_one,show (6:ℝ)*2 = 12 by norm_num] at h
    rw [pair_margin_eq P (by rw [one]; norm_num),one,one_mul]
    simp only [one_mul,div_one] at h ⊢
    exact add_lt_add_left (div_lt_div_of_pos_right (log_lt_log (by norm_num) h)
      (log_pos (by norm_num : (1:ℝ) < 2))) _
  · simpa only [Nat.cast_one] using least

theorem gram_pair_psd_endpoint :
    ∃ P : Cuts (Fin 4), (distanceGram (cutDistance P)).PosSemidef ∧
      width P.w univ = 2 ∧ (∀ i j, i ≠ j → cutDistance P i j = 1) ∧ ¬ GramFull P ∧
      P.quoteSupply S (fun _ => 8) 1 - (∑ i, (1:ℝ) * width P.w (S i)) =
        width P.w univ * (1 + log 12 / log 2) := by
  let P := equidistantCuts (1/2) (by norm_num) le_rfl
  obtain ⟨total,one⟩ := equidistant_widths (1/2) (by norm_num) le_rfl
  have two : width P.w univ = 2 := total.trans (by norm_num)
  change ∀ i j, i ≠ j → cutDistance P i j = 1 at one
  refine ⟨P,?_,two,one,?_,?_⟩
  · rw [cut_gram_iff,equidistant_gram_det (cutDistance_data P).diag one]
    norm_num
  · rw [unit_gram_full_iff P one,two]
    exact unit_width_strict.2.ne'
  have pair (i : Fin 6) : width P.w (S i) = 1 := by
    have all : ∀ i, ∃ j k, j ≠ k ∧ S i = {j,k} := by decide
    obtain ⟨j,k,ne,h⟩ := all i
    rw [h]
    exact one j k ne
  rw [pair_margin_eq P (by rw [two]; norm_num),two]
  norm_num [pair]

/-- A modular comparison where the two metric tests have genuinely
different optimal margins on the same six supports. -/
theorem gram_strict_separation :
    target S (fun _ => 1) ≤ supply S (fun _ => 8) 1 ∧
    (∃ b : ℝ, 1 + log 12 / log 2 < b ∧ ∀ P : Cuts (Fin 4), GramFull P →
      width P.w univ * b ≤
        P.quoteSupply S (fun _ => 8) 1 - ∑ i, (1:ℝ) * width P.w (S i)) ∧
    (∃ P : Cuts (Fin 4), (distanceGram (cutDistance P)).PosSemidef ∧
      width P.w univ = 2 ∧ (∀ i j, i ≠ j → cutDistance P i j = 1) ∧ ¬ GramFull P ∧
      P.quoteSupply S (fun _ => 8) 1 - (∑ i, (1:ℝ) * width P.w (S i)) =
        width P.w univ * (1 + log 12 / log 2)) :=
  ⟨gram_pair_comparison,gram_pair_strict_bound,gram_pair_psd_endpoint⟩

#print axioms gram_pair_comparison
#print axioms gram_pair_cut_bound
#print axioms gram_pair_strict_bound
#print axioms gram_pair_psd_endpoint
#print axioms gram_strict_separation
end ATG.Geo
