import GeoGaussTarget
import GeoFourSquare

/-! A strict symmetric six-edge bound. The three cycles control the
sum of the distances. Equality in the exponential estimate would
require an equilateral tetrahedron with an incorrect full width. -/
namespace ATG.Geo
open Finset Real

theorem three_width_le_pairs (P : Cuts (Fin 4)) :
    3 * width P.w univ ≤ ∑ i, width P.w (Clifford.S i) := by
  have h := ((cut_width_interval (cutDistance_data P) _).mp ⟨P,rfl,rfl⟩).2
  simp only [cutWidthUpper,le_min_iff] at h
  rw [Fin.sum_univ_six]
  change _ ≤ cutDistance P 0 1 + cutDistance P 0 3 + cutDistance P 1 2 +
    cutDistance P 2 3 + cutDistance P 0 2 + cutDistance P 1 3
  linarith only [h.1.1,h.1.2,h.2]

private theorem half_width {D : Fin 4 → Fin 4 → ℝ} (h : ∀ i j, i ≠ j → D i j = 1/2) :
    gramWidth D = (3 * arccos (-(1/3)) / π) / 2 := by
  have strict : strictTriples D := by
    intro i j k ij ik jk
    rw [h i j ij,h i k ik,h k j jk.symm]
    norm_num
  rw [gramWidth,if_pos strict]
  simp +decide only [edgeWidth,edgeAngle,h]
  have rad : (0:ℝ) ≤ (1/2)^2 - (((1/2)^2 + (1/2)^2 - (1/2)^2) / 2)^2 / (1/2)^2 :=
    by norm_num
  simp only [Real.mul_self_sqrt rad]
  norm_num
  ring

theorem gram_not_all_half (P : Cuts (Fin 4)) (full : GramFull P)
    (one : width P.w univ = 1) : ¬ ∀ i, width P.w (Clifford.S i) = 1/2 := by
  intro eq
  have all : ∀ i j : Fin 4, i ≠ j → ∃ k, Clifford.S k = {i,j} := by decide
  have half (i j : Fin 4) (ij : i ≠ j) : cutDistance P i j = 1/2 := by
    obtain ⟨k,hk⟩ := all i j ij
    rw [cutDistance,← hk,eq]
  have geo := ((gram_full_width_iff P).mp full).2
  rw [one,half_width half] at geo
  linarith only [unit_width_strict.2,geo]

private theorem strict_sum (v : Fin 6 → ℝ) (a : ℝ) (total : 6*a ≤ ∑ i, v i)
    (diff : ¬ ∀ i, v i = a) : 6 * (2:ℝ)^a < ∑ i, (2:ℝ)^(v i) := by
  have lp := log_pos (by norm_num : (1:ℝ) < 2)
  push_neg at diff
  obtain ⟨k,hk⟩ := diff
  simp only [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ ∑ i, (log 2 * v i - log 2 * a + 1) * exp (log 2 * a) := by
      rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← mul_sum]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left total lp.le]
    _ < _ := by
      refine sum_lt_sum (fun i _ => ?_) ⟨k,mem_univ _,?_⟩
      · exact (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq
          (by rw [← exp_add,sub_add_cancel])
      · have ne : log 2 * v k - log 2 * a ≠ 0 :=
          sub_ne_zero.mpr (mul_right_injective₀ lp.ne' |>.ne hk)
        exact (mul_lt_mul_of_pos_right (add_one_lt_exp ne) (exp_pos _)).trans_eq
          (by rw [← exp_add,sub_add_cancel])

theorem gram_equal_strict_demand (P : Cuts (Fin 4)) (full : GramFull P)
    (one : width P.w univ = 1) (x t : ℝ) (ht : 0 ≤ t) (hx : 6*t < x) :
    6 * (2:ℝ) ^ (x / 2 - 3*t) <
      ∑ i, (2:ℝ) ^ (x * width P.w (Clifford.S i) - t * ∑ j, width P.w (Clifford.S j)) := by
  let d i := width P.w (Clifford.S i)
  let v i := x * d i - t * ∑ j, d j
  have eq : (∑ i, v i) - 6*(x/2-3*t) = (x-6*t)*((∑ i, d i)-3) := by
    simp only [v,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  apply strict_sum v
  · have bound : 3 ≤ ∑ i, d i := by simpa only [one,mul_one] using three_width_le_pairs P
    rw [← sub_nonneg,eq]
    exact mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr bound)
  intro bad
  simp only [bad,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,sub_self] at eq
  have total := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left (sub_pos.mpr hx).ne')
  apply gram_not_all_half P full one
  intro i
  have h := bad i
  rw [show v i = x * d i - t * ∑ j, d j from rfl,total] at h
  apply mul_left_cancel₀ (by linarith : x ≠ 0)
  change x * d i = _
  linarith only [h]

theorem gram_equal_strict (P : Cuts (Fin 4)) (full : GramFull P)
    (one : width P.w univ = 1) (x : ℝ) (hx : 0 < x) :
    6 * (2:ℝ) ^ (x / 2) < ∑ i, (2:ℝ) ^ (x * width P.w (Clifford.S i)) := by
  simpa only [mul_zero,zero_mul,sub_zero] using
    gram_equal_strict_demand P full one x 0 le_rfl (by simpa using hx)

#print axioms three_width_le_pairs
#print axioms gram_not_all_half
#print axioms gram_equal_strict_demand
#print axioms gram_equal_strict
end ATG.Geo
