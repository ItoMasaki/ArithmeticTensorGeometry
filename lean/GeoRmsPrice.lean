import GeoRmsGeometry
import GeoRmsMass
import GeoRmsSlope
import GeoFourSquare

/-! Diagonal demands against four equally priced sides and two idle
branches. The mass estimate keeps both idle branches in the price. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Finset Real

def sideBits (d : ℕ) (i : Fin 6) : ℕ := if i < 4 then d else 0

def diagonalCost (P : Cuts (Fin 4)) (a b : ℝ) :=
  a * cutDistance P 0 2 + b * cutDistance P 1 3

def sideMargin (a b : ℝ) (d k : ℕ) : ℝ :=
  (k : ℝ) + log (4 * (2:ℝ) ^ ((d:ℝ)/2) + 2) / log 2 - sqrt (a^2 + b^2)

def sideSlope (a b : ℝ) (d : ℕ) : Prop :=
  2 * sqrt (a^2 + b^2) ≤ (d:ℝ) * (4 * (2:ℝ) ^ ((d:ℝ)/2)) /
    (4 * (2:ℝ) ^ ((d:ℝ)/2) + 2)

theorem side_quote (P : Cuts (Fin 4)) (pos : 0 < width P.w univ) (d k : ℕ) :
    P.quoteSupply Clifford.S (sideBits d) k =
    width P.w univ * ((k:ℝ) +
      log ((∑ i, (2:ℝ) ^ ((d:ℝ) * normalizedSides P i)) + 2) / log 2) := by
  rw [Cuts.quoteSupply,sumPrice,if_neg pos.ne',mul_add,add_comm,mul_comm (k:ℝ)]
  simp +decide [Fin.sum_univ_succ,sideBits,Clifford.S,normalizedSides,
    cutDistance,Matrix.cons_val,← mul_div_assoc,add_assoc]
  ring_nf

theorem side_margin_bound (P : Cuts (Fin 4)) (full : GramFull P)
    (a b : ℝ) (d k : ℕ) (hd : 8 ≤ d) (slope : sideSlope a b d) :
    width P.w univ * sideMargin a b d k ≤
      P.quoteSupply Clifford.S (sideBits d) k - diagonalCost P a b := by
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with z|pos
  · simp [diagonalCost,cutDistance,Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total z.symm]
  obtain ⟨hs,cover,half⟩ := normalized_sides P pos
  have mass : 4 * (2:ℝ) ^ ((d:ℝ) * sideRms P) + 2 ≤
      (∑ i, (2:ℝ) ^ ((d:ℝ) * normalizedSides P i)) + 2 :=
    add_le_add_right (rms_side_mass _ hs cover d (by exact_mod_cast hd)) _
  have price := div_le_div_of_nonneg_right (log_le_log (by positivity) mass)
    (log_pos (by norm_num : (1:ℝ) < 2)).le
  have diag := rms_diagonal_bound P full pos a b
  have tangent := rms_log_slope d 0 (sqrt (a^2+b^2)) _ half (by
    simpa only [rpow_zero,mul_one] using slope)
  rw [rpow_zero,mul_one] at tangent
  rw [side_quote P pos,← le_div_iff₀' pos,sub_div,mul_div_cancel_left₀ _ pos.ne',
    sideMargin,diagonalCost]
  linarith only [diag,tangent,price]

#print axioms side_quote
#print axioms side_margin_bound
end ATG.Geo
