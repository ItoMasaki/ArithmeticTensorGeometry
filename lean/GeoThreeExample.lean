import GeoThreeTarget
import SliceThree

/-! Reprove the equilateral obstruction and separate the new test
from the combination of all line prices and the equilateral price. -/
noncomputable section
namespace ATG.Geo.TriangleGap
open ATG.Precision ATG.Slices Finset Real
open scoped Classical

private theorem proper_single : ∀ i : Fin 3, Cross {i} univ := by
  unfold Cross
  decide

private def weights (a : Fin 3 → ℝ) (nn : ∀ i, 0 ≤ a i) : Cuts (Fin 3) where
  w L := ∑ i, if L = {i} then a i else 0
  nn L := sum_nonneg fun i _ => by split <;> [exact nn i; exact le_rfl]
  proper L h := by
    refine sum_eq_zero fun i _ => if_neg ?_
    rintro rfl
    exact h (proper_single i)

private theorem weighted_width (a : Fin 3 → ℝ) (nn : ∀ i, 0 ≤ a i) (s : Finset (Fin 3)) :
    width (weights a nn).w s = ∑ i : Fin 3, if Cross {i} s then a i else 0 := by
  rw [width,← sum_filter]
  simp only [weights]
  rw [sum_comm]
  simp [sum_ite_eq',mem_filter]

def unitCuts := weights (fun _ => 1/2) (fun _ => by norm_num)

theorem unit_edge (e : Fin 3) : width unitCuts.w (edges e) = 1 := by
  have two : ∀ j, (edges j).card = 2 := by decide
  rw [unitCuts,weighted_width]
  simp only [triangle_incident,← sum_filter,filter_mem_eq_inter,univ_inter]
  norm_num [two,nsmul_eq_mul]

theorem unit_total : width unitCuts.w univ = 3/2 := by
  norm_num [unitCuts,weighted_width,proper_single,nsmul_eq_mul]

theorem obstruction_of_three_target :
    ¬ (target edges (fun _ => 3) ≤ supply edges (fun _ => 6) 0) := by
  intro rel
  have price := three_target unitCuts edges (by decide) (fun _ => 3) (fun _ => 6) 0 rel
  apply not_le_of_gt equilateral
  norm_num [Cuts.quoteSupply,unit_edge,unit_total,nsmul_eq_mul] at price ⊢
  exact price

/-- The larger branch is attached to the short edge, {2,0}. -/
def menu (i : Fin 3) : ℕ := if i = 2 then 12 else 8

theorem menu_lines (z : Fin 3 → ℝ) :
    ∑ i, 5 * width (line z).w (edges i) ≤ (line z).quoteSupply edges menu 2 := by
  simpa using lines_of_min z 5 2 menu (by decide)

theorem menu_equilateral :
    ∑ i, 5 * width unitCuts.w (edges i) ≤ unitCuts.quoteSupply edges menu 2 := by
  have branch := one_branch (fun _ : Fin 3 => 1) menu
    (by norm_num : (0:ℝ) ≤ 3/2) 2
  norm_num [Cuts.quoteSupply,unit_edge,unit_total,nsmul_eq_mul,menu] at branch ⊢
  linarith

def isosceles := weights (fun i => if i = 1 then 2 else 1)
  (fun i => by dsimp only; split <;> norm_num)

theorem isosceles_edge (i : Fin 3) :
    width isosceles.w (edges i) = if i = 2 then 2 else 3 := by
  rw [isosceles,weighted_width]
  simp only [triangle_incident]
  fin_cases i <;> simp +decide [Fin.sum_univ_three,edges] <;> norm_num

theorem isosceles_total : width isosceles.w univ = 4 := by
  norm_num [isosceles,weighted_width,proper_single,Fin.sum_univ_three,show (2 : Fin 3) ≠ 1 by decide]

/-- The demand has price 40. Each normalized branch exponent is six,
so the selector and menu together cost only 8 + 4 log₂(192). -/
theorem menu_gap :
    isosceles.quoteSupply edges menu 2 < ∑ i, 5 * width isosceles.w (edges i) := by
  have six : (2:ℝ) ^ (6:ℝ) = 64 := by
    rw [show (6:ℝ) = (↑(6:ℕ) : ℝ) by norm_num,rpow_natCast]
    norm_num
  have lt : log 192 / log 2 < 8 := by
    have eight : log 256 / log 2 = 8 := by simpa using bits_pow 8
    exact (div_lt_div_of_pos_right (log_lt_log (by norm_num : (0:ℝ) < 192)
      (by norm_num : (192:ℝ) < 256)) (log_pos (by norm_num : (1:ℝ) < 2))).trans_eq eight
  norm_num [Cuts.quoteSupply,sumPrice,isosceles_total,isosceles_edge,menu,Fin.sum_univ_three,
    show (1 : Fin 3) ≠ 2 by decide,show (0 : Fin 3) ≠ 2 by decide,six]
  linarith

theorem menu_obstruction :
    ¬ (target edges (fun _ => 5) ≤ supply edges menu 2) := by
  intro rel
  apply not_le_of_gt menu_gap
  simpa using three_target isosceles edges (by decide) (fun _ => 5) menu 2 rel

#print axioms obstruction_of_three_target
#print axioms menu_lines
#print axioms menu_equilateral
#print axioms menu_gap
#print axioms menu_obstruction
end ATG.Geo.TriangleGap
