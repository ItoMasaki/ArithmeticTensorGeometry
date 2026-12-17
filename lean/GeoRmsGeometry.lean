import GeoGaussTarget
import GeoGramInterval
import GeoQuadDistance

/-! Root-mean-square control of the two diagonals in units of full width.
The four side coordinates use the order 01, 03, 12, 23. -/
noncomputable section
namespace ATG.Geo
open Finset

def normalizedSides (P : Cuts (Fin 4)) : Fin 4 → ℝ :=
  fun i => ![cutDistance P 0 1,cutDistance P 0 3,cutDistance P 1 2,cutDistance P 2 3] i /
    width P.w univ

def sideRms (P : Cuts (Fin 4)) : ℝ :=
  Real.sqrt ((∑ i, normalizedSides P i ^ 2) / 4)

theorem normalized_sides (P : Cuts (Fin 4)) (pos : 0 < width P.w univ) :
    (∀ i, 0 ≤ normalizedSides P i) ∧ 2 ≤ ∑ i, normalizedSides P i ∧ 1/2 ≤ sideRms P := by
  have upper := ((cut_width_interval (cutDistance_data P) _).mp ⟨P,rfl,rfl⟩).2
  simp only [cutWidthUpper,le_min_iff] at upper
  have total : 2 ≤ ∑ i, normalizedSides P i := by
    rw [Fin.sum_univ_four]
    change 2 ≤ cutDistance P 0 1 / _ + cutDistance P 0 3 / _ +
      cutDistance P 1 2 / _ + cutDistance P 2 3 / _
    rw [← add_div,← add_div,← add_div,le_div_iff₀ pos]
    linarith only [upper.1.2]
  refine ⟨?_,total,?_⟩
  · intro i
    apply div_nonneg _ pos.le
    fin_cases i <;> exact (cutDistance_data P).nn _ _
  have centered : 0 ≤ ∑ i, (normalizedSides P i ^ 2 - normalizedSides P i + 1/4) :=
    sum_nonneg fun i _ => by linarith only [sq_nonneg (normalizedSides P i - 1/2)]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at centered
  unfold sideRms
  apply Real.le_sqrt_of_sq_le
  linarith only [total,centered]

/-- Euler's quadrilateral identity controls the Euclidean norm of the diagonal pair.
The two coefficients may have arbitrary signs. -/
theorem rms_diagonal_bound (P : Cuts (Fin 4)) (full : GramFull P)
    (pos : 0 < width P.w univ) (a b : ℝ) :
    (a * cutDistance P 0 2 + b * cutDistance P 1 3) / width P.w univ ≤
      2 * Real.sqrt (a^2+b^2) * sideRms P := by
  obtain ⟨h,_⟩ := full
  have diag : cutDistance P 0 2 ^ 2 + cutDistance P 1 3 ^ 2 ≤
      cutDistance P 0 1 ^ 2 + cutDistance P 0 3 ^ 2 +
        cutDistance P 1 2 ^ 2 + cutDistance P 2 3 ^ 2 := by
    let p := gramPlacement P h
    have identity := quad_identity (p 0) (p 1) (p 3) (p 2)
    rw [dist_comm (p 3) (p 2)] at identity
    simp only [gramPlacement_pairs P h]
    linarith only [identity,sq_nonneg (‖(p 0 - p 1) + (p 2 - p 3)‖)]
  have cs : (a * cutDistance P 0 2 + b * cutDistance P 1 3)^2 ≤
      (a^2+b^2) * (cutDistance P 0 2 ^ 2 + cutDistance P 1 3 ^ 2) := by
    linarith only [sq_nonneg (a * cutDistance P 1 3 - b * cutDistance P 0 2)]
  unfold sideRms
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    div_pow,Fin.sum_univ_four]
  change _ ≤ 2^2 * (a^2+b^2) *
    (((cutDistance P 0 1 / width P.w univ)^2 + (cutDistance P 0 3 / width P.w univ)^2 +
      (cutDistance P 1 2 / width P.w univ)^2 + (cutDistance P 2 3 / width P.w univ)^2) / 4)
  refine (div_le_div_of_nonneg_right (cs.trans
    (mul_le_mul_of_nonneg_left diag (by positivity))) (pow_pos pos 2).le).trans ?_
  exact le_of_eq (by ring)

#print axioms normalized_sides
#print axioms rms_diagonal_bound
end ATG.Geo
