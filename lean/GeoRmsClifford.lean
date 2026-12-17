import GeoRmsSharp
import GeoRmsRegionGap

/-! The exact geometric margin on the Clifford network. A feasible
point of the older product region prevents even a five-bit guarantee
there, for every choice of subdivision. -/
noncomputable section
namespace ATG.Geo.Clifford
open ATG.ModOrder ATG.Precision ATG.Partition Real Finset

def sharpMargin : ℝ := 1 + log (4 * (2:ℝ) ^ (517:ℝ) + 2) / log 2 - sqrt (9^2+512^2)

private theorem margin_eq : sharpMargin = sideMargin 9 512 1034 1 := by
  rw [sharpMargin,sideMargin,Nat.cast_one,Nat.cast_ofNat,show (1034:ℝ)/2 = 517 by norm_num]

theorem sharp_margin_lower : 792/100 < sharpMargin := by
  have root : sqrt (9^2+512^2) < 51208/100 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have add : (2:ℝ) ^ (519:ℝ) = 4 * (2:ℝ) ^ (517:ℝ) := by
    rw [show (519:ℝ) = 2 + 517 by norm_num, rpow_add (by norm_num : (0:ℝ)<2),rpow_two]
    norm_num
  have h := log_lt_log (by positivity : 0 < (2:ℝ) ^ (519:ℝ))
    (show (2:ℝ) ^ (519:ℝ) < 4 * (2:ℝ) ^ (517:ℝ) + 2 by rw [add]; linarith)
  rw [log_rpow (by norm_num : (0:ℝ)<2)] at h
  have le := (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr h
  unfold sharpMargin
  linarith only [le,root]

private theorem cost (P : Cuts (Fin 4)) :
    (∑ i, (t i : ℝ) * width P.w (S i)) = diagonalCost P 9 512 := by
  simp +decide [diagonalCost,cutDistance,Fin.sum_univ_succ,S,t,Matrix.cons_val]

theorem sharp_margin_iff (m : ℝ) :
    (∀ P : Cuts (Fin 4), GramFull P → width P.w univ * m ≤
      P.quoteSupply S x 1 - ∑ i, (t i : ℝ) * width P.w (S i)) ↔ m ≤ sharpMargin := by
  simp_rw [cost,margin_eq]
  exact side_margin_iff 9 512 (by norm_num) (by norm_num) 1034 1 (by decide)
    (by simpa only [sideSlope,Nat.cast_ofNat,rpow_zero,mul_one] using clifford_slope) m

theorem sharp_margin_attained :
    ∃ P : Cuts (Fin 4), GramFull P ∧ 0 < width P.w univ ∧
      P.quoteSupply S x 1 - (∑ i, (t i : ℝ) * width P.w (S i)) = width P.w univ * sharpMargin := by
  simp_rw [cost,margin_eq]
  exact side_margin_attained 9 512 (by norm_num) (by norm_num) 1034 1

theorem gram_region_separation {J : Type} {σ : J → RegionChord} (cover : CoversRatios σ) :
    target S t ≤ supply S x 1 ∧
    (¬ RegionCover σ (cutPayoff cuts S t S x 1) 5) ∧
    ∀ P : Cuts (Fin 4), GramFull P → width P.w univ * sharpMargin ≤
      P.quoteSupply S x 1 - ∑ i, (t i : ℝ) * width P.w (S i) := by
  refine ⟨square_comparison,?_,(sharp_margin_iff _).mpr le_rfl⟩
  intro cert
  obtain ⟨P,adm,_,gap⟩ := region_below_five
  exact (not_lt.mpr (four_region_bound adm cover cert)) (by rwa [mul_comm] at gap)

#print axioms sharp_margin_lower
#print axioms sharp_margin_iff
#print axioms sharp_margin_attained
#print axioms gram_region_separation
end ATG.Geo.Clifford
