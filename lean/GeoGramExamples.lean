import GeoGramMetric
import GeoRegionExample
import GeoQuadSharp

/-! Exact Gram determinants on the three-spoke star, Hamming square,
unit square and unit regular tetrahedron. The star separates the
product test from Euclidean realizability of the pair distances. -/
namespace ATG.Geo

theorem distanceGram_det_six {D : Fin 4 → Fin 4 → ℝ} (h : DistanceData D) :
    let x := D 0 1 ^ 2
    let y := D 0 2 ^ 2
    let z := D 0 3 ^ 2
    let a := (x+y-D 1 2 ^ 2)/2
    let b := (x+z-D 1 3 ^ 2)/2
    let c := (y+z-D 2 3 ^ 2)/2
    (distanceGram D).det = x*y*z + 2*a*b*c - x*c^2 - y*b^2 - z*a^2 := by
  have sym (i j) : distanceGram D j i = distanceGram D i j :=
    (distanceGram_hermitian h).apply i j
  dsimp only
  rw [Matrix.det_fin_three,sym 0 1,sym 0 2,sym 1 2,distanceGram_diag h,
    distanceGram_diag h,distanceGram_diag h]
  simp only [distanceGram,Matrix.of_apply,show (0:Fin 3).succ = 1 by rfl,
    show (1:Fin 3).succ = 2 by rfl,show (2:Fin 3).succ = 3 by rfl]
  ring

theorem threeSpoke_gram_det : (distanceGram (cutDistance threeSpoke)).det = -4 := by
  obtain ⟨_,a,b,c,d,f,g⟩ := quad_profile threeSpoke (Equiv.refl _)
  simp +decide [quadMass,threeSpoke,Finset.card_compl] at a b c d f g
  rw [distanceGram_det_six (cutDistance_data threeSpoke)]
  norm_num [cutDistance,threeSpoke,a,b,c,d,f,g]

theorem threeSpoke_gram_separation :
    RegionAdmissible threeSpoke ∧ ¬ (distanceGram (cutDistance threeSpoke)).PosSemidef := by
  refine ⟨threeSpoke_admissible,?_⟩
  rw [cut_gram_iff,threeSpoke_gram_det]
  norm_num

namespace Clifford

theorem square_gram_det : (distanceGram (cutDistance square)).det = -16 := by
  obtain ⟨_,a,b,c,d,f,g⟩ := quad_profile square (Equiv.refl _)
  simp +decide [quadMass,square] at a b c d f g
  rw [distanceGram_det_six (cutDistance_data square)]
  norm_num [cutDistance,square,a,b,c,d,f,g]

theorem square_gram_not_psd : ¬ (distanceGram (cutDistance square)).PosSemidef := by
  rw [cut_gram_iff,square_gram_det]
  norm_num

end Clifford

theorem unitSquare_gram_det : (distanceGram squareWidth).det = 0 := by
  obtain ⟨P,w,_⟩ := hilbert_cuts unitSquare
  have eq : cutDistance P = squareWidth := funext fun i => funext fun j => w _ (by simp)
  obtain ⟨a,b,c,d,f,g⟩ := square_widths
  rw [distanceGram_det_six (eq ▸ cutDistance_data P)]
  norm_num [a,b,c,d,f,g,Real.sq_sqrt]

theorem equidistant_gram_det {D : Fin 4 → Fin 4 → ℝ} (diag : ∀ i, D i i = 0)
    (one : ∀ i j, i ≠ j → D i j = 1) : (distanceGram D).det = 1/2 := by
  simp +decide [Matrix.det_fin_three,distanceGram,diag,one]
  norm_num

#print axioms distanceGram_det_six
#print axioms threeSpoke_gram_det
#print axioms threeSpoke_gram_separation
#print axioms Clifford.square_gram_det
#print axioms Clifford.square_gram_not_psd
#print axioms unitSquare_gram_det
#print axioms equidistant_gram_det
end ATG.Geo
