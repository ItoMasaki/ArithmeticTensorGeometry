import GeoThreeFlat
import GeoThreeExample

/-! One function on the isosceles placement handles three label
families with different arities and both price laws. -/
namespace ATG.Geo.TriangleGap
open ATG.ModOrder ATG.Precision Finset Real

def longEdges (b : Bool) := edges (if b then 1 else 0)

/-- Each long edge contributes 2³ to the normalized sum.
Four repeated empty supports still contribute four distinct branches,
independently of their bit counts. -/
theorem common_prices {H : Based (Fin 3) → ℝ} (h : CommonFlat (width isosceles.w) H)
    (x : Fin 4 → ℕ) :
    H (target edges (fun _ => 5)) = 40 ∧
    H (supply longEdges (fun _ => 4) 1) = 20 ∧
    H (supply (fun _ : Fin 4 => ∅) x 0) = 8 := by
  refine ⟨?_,?_,?_⟩
  · rw [h.on_target]
    norm_num [isosceles_edge,Fin.sum_univ_three,show (1 : Fin 3) ≠ 2 by decide,
      show (0 : Fin 3) ≠ 2 by decide]
  · have length (b) : width isosceles.w (longEdges b) = 3 := by
      cases b <;> rw [longEdges,isosceles_edge] <;> simp +decide
    have eight : (2:ℝ) ^ (3:ℝ) = 8 :=
      (rpow_natCast (2:ℝ) 3).trans (by norm_num)
    have four : log 16 / log 2 = 4 := by simpa using bits_pow 4
    rw [h.on_supply]
    norm_num [length,isosceles_total,sumPrice,Fintype.sum_bool,eight,four]
  · have two : log 4 / log 2 = 2 := by simpa using bits_pow 2
    rw [h.on_supply]
    norm_num [isosceles_total,sumPrice,nsmul_eq_mul,two]

/-- Instantiate the three laws with the same concrete extremal map. -/
theorem isosceles_prices (x : Fin 4 → ℕ) :
    let H := commonLower (width isosceles.w)
    H (target edges (fun _ => 5)) = 40 ∧
    H (supply longEdges (fun _ => 4) 1) = 20 ∧
    H (supply (fun _ : Fin 4 => ∅) x 0) = 8 :=
  common_prices (three_common isosceles (by decide)) x

#print axioms common_prices
#print axioms isosceles_prices
end ATG.Geo.TriangleGap
