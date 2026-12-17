import GeoRmsRhombus

/-! A planar integer witness with unequal side lengths. Its diagonals meet
at the origin, so its full width equals half the perimeter. -/
namespace ATG.Geo
open Finset

theorem asym_example_witness :
    ∃ P : Cuts (Fin 4), GramFull P ∧
      10241581 ≤ width P.w univ ∧ width P.w univ ≤ 10241583 ∧
      cutDistance P 0 1 ≤ 5128209 ∧ cutDistance P 0 3 ≤ 5113374 ∧
      cutDistance P 1 2 ≤ 5118319 ∧ cutDistance P 2 3 ≤ 5123264 ∧
      180271 ≤ cutDistance P 0 2 ∧ 10240000 ≤ cutDistance P 1 3 := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[90000,-4946],!₂[0,5122473],!₂[-90000,4946],!₂[0,-5117527]]
  obtain ⟨P,w,tight⟩ := cycle_cuts p (by
    refine ⟨1/2,5122473/10240000,by norm_num,by norm_num,?_⟩
    simp only [p,Matrix.cons_val]
    ext i
    fin_cases i <;> norm_num [WithLp.equiv_symm_pi_apply])
  have pairs := ((cut_hilbert_widths_iff P p).mp w).1
  have lengths :
      (5128208 ≤ cutDistance P 0 1 ∧ cutDistance P 0 1 ≤ 5128209) ∧
      (5113373 ≤ cutDistance P 0 3 ∧ cutDistance P 0 3 ≤ 5113374) ∧
      (5118318 ≤ cutDistance P 1 2 ∧ cutDistance P 1 2 ≤ 5118319) ∧
      (5123263 ≤ cutDistance P 2 3 ∧ cutDistance P 2 3 ≤ 5123264) ∧
      180271 ≤ cutDistance P 0 2 ∧ 10240000 ≤ cutDistance P 1 3 := by
    simp only [pairs,EuclideanSpace.dist_eq,Fin.sum_univ_two,p,Matrix.cons_val,
      WithLp.equiv_symm_pi_apply,Real.dist_eq,sq_abs]
    repeat' apply And.intro
    all_goals first | apply Real.le_sqrt_of_sq_le | apply Real.sqrt_le_iff.mpr
    all_goals norm_num
  obtain ⟨s01,s03,s12,s23,diag⟩ := lengths
  refine ⟨P,gram_full_of_hilbert P p w,?_,?_,s01.2,s03.2,s12.2,s23.2,diag⟩
  all_goals
    rw [pair_comm 3 0] at tight
    unfold cutDistance at s01 s03 s12 s23
    linarith only [s01,s03,s12,s23,tight]

#print axioms asym_example_witness
end ATG.Geo
