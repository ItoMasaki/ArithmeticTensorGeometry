import GeoThreeExample
import GeoThreeSupply

/-! A supply comparison that passes every line and the unit equilateral
price test. The edge widths (3,3,2) reverse the inequality. -/
namespace ATG.Geo.TriangleGap
open ATG.Precision Finset Real

/-- A right-hand menu, in the cyclic order of the three edges. -/
def largeMenu (i : Fin 3) : ℕ := if i = 2 then 24 else 16

/-- At most four bits per branch, two bits to identify a branch and
ten selector bits. This estimate also covers a collapsed line. -/
private theorem left_upper (P : Cuts (Fin 3)) :
    P.quoteSupply edges (fun _ => 4) 10 ≤ 16 * width P.w univ := by
  have le (i) := width_mono _ P.nn (subset_univ (edges i))
  rcases (width_nonneg _ P.nn univ).eq_or_lt with zero|pos
  · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  rw [Cuts.quoteSupply,sumPrice,if_neg pos.ne']
  obtain ⟨i,hi⟩ := supply_cost (fun i => width P.w (edges i)) (fun _ => 4) _ pos
  have bits : log 3 / log 2 ≤ 2 := by
    have two : log 4 / log 2 = 2 := by simpa using bits_pow 2
    exact (div_le_div_of_nonneg_right (log_le_log (by norm_num : (0:ℝ) < 3)
      (by norm_num : (3:ℝ) ≤ 4)) (log_pos (by norm_num : (1:ℝ) < 2)).le).trans_eq two
  norm_num at hi ⊢
  linarith [le i,mul_le_mul_of_nonneg_left bits pos.le]

theorem supply_lines (z : Fin 3 → ℝ) :
    (line z).quoteSupply edges (fun _ => 4) 10 ≤ (line z).quoteSupply edges largeMenu 0 := by
  obtain ⟨i,hi⟩ := spanning z
  have branch := one_branch (fun j => width (line z).w (edges j)) largeMenu
    (width_nonneg _ (line z).nn univ) i
  have sz : (16:ℝ) ≤ largeMenu i := by
    exact_mod_cast (show ∀ j, 16 ≤ largeMenu j by decide) i
  refine (left_upper (line z)).trans ?_
  rw [Cuts.quoteSupply,Nat.cast_zero,zero_mul,add_zero]
  exact (mul_le_mul sz hi (width_nonneg _ (line z).nn _) (Nat.cast_nonneg _)).trans branch

theorem supply_equilateral :
    unitCuts.quoteSupply edges (fun _ => 4) 10 ≤ unitCuts.quoteSupply edges largeMenu 0 := by
  refine (left_upper unitCuts).trans ?_
  have branch := one_branch (fun _ : Fin 3 => 1) largeMenu
    (by norm_num : (0:ℝ) ≤ 3/2) 2
  norm_num [Cuts.quoteSupply,unit_edge,unit_total,largeMenu] at branch ⊢
  exact branch

/-- The left normalized size is 2^10 (8 + 8 + 4) = 20480, whereas
the right normalized size is 3 · 2^12 = 12288. -/
theorem supply_gap :
    isosceles.quoteSupply edges largeMenu 0 < isosceles.quoteSupply edges (fun _ => 4) 10 := by
  have two : (2:ℝ) ^ (2:ℝ) = 4 :=
    (rpow_natCast (2:ℝ) 2).trans (by norm_num)
  have three : (2:ℝ) ^ (3:ℝ) = 8 :=
    (rpow_natCast (2:ℝ) 3).trans (by norm_num)
  have twelve : (2:ℝ) ^ (12:ℝ) = 4096 :=
    (rpow_natCast (2:ℝ) 12).trans (by norm_num)
  have gap := div_lt_div_of_pos_right (log_lt_log (by norm_num : (0:ℝ) < 12288)
    (by norm_num : (12288:ℝ) < 20 * 1024)) (log_pos (by norm_num : (1:ℝ) < 2))
  have ten : log 1024 / log 2 = 10 := by simpa using bits_pow 10
  rw [log_mul (by norm_num : (20:ℝ) ≠ 0) (by norm_num : (1024:ℝ) ≠ 0),add_div,ten] at gap
  norm_num [Cuts.quoteSupply,sumPrice,isosceles_total,isosceles_edge,largeMenu,Fin.sum_univ_three,
    show (1 : Fin 3) ≠ 2 by decide,show (0 : Fin 3) ≠ 2 by decide,two,three,twelve]
  linarith

theorem supply_obstruction :
    ¬ (supply edges (fun _ => 4) 10 ≤ supply edges largeMenu 0) := by
  intro rel
  exact (not_le_of_gt supply_gap)
    (three_supply isosceles edges (by decide) (fun _ => 4) 10 largeMenu 0 rel)

#print axioms supply_lines
#print axioms supply_equilateral
#print axioms supply_gap
#print axioms supply_obstruction
end ATG.Geo.TriangleGap
