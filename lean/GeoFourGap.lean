import GeoFourSquare
import GeoThreeTarget

/-! Two crossing cuts give the Hamming square. Each side has width one
and each diagonal has width two. The menu and selector together cost
strictly less than the eight units left after paying for one side. -/
noncomputable section
namespace ATG.Geo.Clifford
open ATG.Precision Finset Real
open scoped Classical

def square : Cuts (Fin 4) where
  w L := (if L = {0,1} then 1 else 0) + (if L = {0,3} then 1 else 0)
  nn L := by split_ifs <;> norm_num
  proper L no := by
    have a : L ≠ {0,1} := by rintro rfl; exact no (by unfold Cross; decide)
    have b : L ≠ {0,3} := by rintro rfl; exact no (by unfold Cross; decide)
    simp [a,b]

private theorem square_width (s : Finset (Fin 4)) :
    width square.w s = (if Cross {0,1} s then 1 else 0) +
      (if Cross {0,3} s then 1 else 0) := by
  rw [width,← sum_filter]
  simp [square,sum_add_distrib,sum_ite_eq',mem_filter]

theorem square_total : width square.w univ = 2 := by
  rw [square_width,if_pos (by unfold Cross; decide),if_pos (by unfold Cross; decide)]
  norm_num

theorem square_nonempty : ∀ i, (S i).Nonempty := by decide

theorem square_edge (i : Fin 6) : width square.w (S i) = if i < 4 then 1 else 2 := by
  rw [square_width]
  fin_cases i <;> simp +decide [Cross,S] <;> norm_num

theorem square_demand : ∑ a, (t a : ℝ) * width square.w (S a) = 1042 := by
  simp +decide [square_edge,Fin.sum_univ_succ,t]
  norm_num

theorem square_gap : square.quoteSupply S x 1 < ∑ a, (t a : ℝ) * width square.w (S a) := by
  have bits : log 6 / log 2 < 3 := by
    have three : log 8 / log 2 = 3 := by simpa using bits_pow 3
    exact (div_lt_div_of_pos_right (log_lt_log (by norm_num : (0:ℝ) < 6)
      (by norm_num : (6:ℝ) < 8)) (log_pos (by norm_num : (1:ℝ) < 2))).trans_eq three
  obtain ⟨i,hi⟩ := supply_cost (fun a => width square.w (S a)) x 2 (by norm_num)
  have bound : (x i : ℝ) * width square.w (S i) ≤ 1034 := by
    rw [square_edge,x]
    split <;> norm_num
  rw [square_demand,Cuts.quoteSupply,square_total,sumPrice,if_neg (by norm_num : (2:ℝ) ≠ 0)]
  norm_num only [Fintype.card_fin,Nat.cast_ofNat,Nat.cast_one] at hi ⊢
  linarith

#print axioms square_total
#print axioms square_nonempty
#print axioms square_edge
#print axioms square_demand
#print axioms square_gap
end ATG.Geo.Clifford
