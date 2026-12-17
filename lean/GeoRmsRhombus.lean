import GeoQuadBoundary
import GeoGramFull

/-! A planar rhombus with prescribed half-diagonals. The construction
also covers a segment and a single point. -/
noncomputable section
namespace ATG.Geo
open Finset

theorem rms_rhombus (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ P : Cuts (Fin 4), GramFull P ∧ width P.w univ = 2 * Real.sqrt (a^2+b^2) ∧
      cutDistance P 0 1 = Real.sqrt (a^2+b^2) ∧ cutDistance P 0 3 = Real.sqrt (a^2+b^2) ∧
      cutDistance P 1 2 = Real.sqrt (a^2+b^2) ∧ cutDistance P 2 3 = Real.sqrt (a^2+b^2) ∧
      cutDistance P 0 2 = 2*a ∧ cutDistance P 1 3 = 2*b := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[a,0],!₂[0,b],!₂[-a,0],!₂[0,-b]]
  obtain ⟨P,w,tight⟩ := cycle_cuts p (by
    refine ⟨1/2,1/2,by norm_num,by norm_num,?_⟩
    simp only [p,Matrix.cons_val]
    ext i
    fin_cases i <;> norm_num [WithLp.equiv_symm_pi_apply])
  have pairs := ((cut_hilbert_widths_iff P p).mp w).1
  have lengths : cutDistance P 0 1 = Real.sqrt (a^2+b^2) ∧
      cutDistance P 0 3 = Real.sqrt (a^2+b^2) ∧ cutDistance P 1 2 = Real.sqrt (a^2+b^2) ∧
      cutDistance P 2 3 = Real.sqrt (a^2+b^2) ∧ cutDistance P 0 2 = 2*a ∧
      cutDistance P 1 3 = 2*b := by
    simp only [pairs,EuclideanSpace.dist_eq,Fin.sum_univ_two,p,Matrix.cons_val,
      WithLp.equiv_symm_pi_apply]
    simp [Real.dist_eq,sq_abs,← two_mul,Real.sqrt_sq (show 0 ≤ 2*a by positivity),
      Real.sqrt_sq (show 0 ≤ 2*b by positivity)]
  refine ⟨P,gram_full_of_hilbert P p w,?_,lengths⟩
  obtain ⟨e01,e03,e12,e23,_,_⟩ := lengths
  unfold cutDistance at e01 e03 e12 e23
  rw [pair_comm 3 0,e01,e12,e23,e03] at tight
  linarith only [tight]

#print axioms rms_rhombus
end ATG.Geo
