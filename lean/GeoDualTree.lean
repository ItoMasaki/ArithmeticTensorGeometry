import GeoQuadCrossing

/-! Interpolating the two diagonal replacements preserves their common
balanced direction. This gives a single tree for every split of the gap. -/
noncomputable section
namespace ATG.Geo
open Finset
open scoped Classical

/-- The share of the gap charged to a support when the diagonal 02
receives fraction z and the diagonal 13 receives the remaining fraction. -/
def splitCharge (z : ℝ) (s : Finset (Fin 4)) : ℝ :=
  z * ((diagonalCount {0,2} s : ℝ) / 2) + (1-z) * ((diagonalCount {1,3} s : ℝ) / 2)

/-- The total and the three opposite pair sums determine all balanced
masses, counting both orientations of each partition. -/
private theorem same_direction {A Q : Cuts (Fin 4)} (one : A.OneBalanced)
    (total : width A.w univ = width Q.w univ)
    (s01 : width A.w {0,1} + width A.w {2,3} = width Q.w {0,1} + width Q.w {2,3})
    (s02 : width A.w {0,2} + width A.w {1,3} = width Q.w {0,2} + width Q.w {1,3})
    (s03 : width A.w {0,3} + width A.w {1,2} = width Q.w {0,3} + width Q.w {1,2}) :
    Q.OneBalanced := by
  have mass (M : Finset (Fin 4)) (h : M = {0,1} ∨ M = {0,2} ∨ M = {0,3}) :
      quadMass A M = quadMass Q M := by
    obtain ⟨atot,a01,a23,a02,a13,a03,a12⟩ := quad_profile A (Equiv.refl _)
    obtain ⟨qtot,q01,q23,q02,q13,q03,q12⟩ := quad_profile Q (Equiv.refl _)
    simp only [Equiv.refl_apply] at atot a01 a23 a02 a13 a03 a12 qtot q01 q23 q02 q13 q03 q12
    rw [atot,qtot] at total
    rw [a01,a23,q01,q23] at s01
    rw [a02,a13,q02,q13] at s02
    rw [a03,a12,q03,q12] at s03
    rcases h with rfl|rfl|rfl <;>
      linarith only [total,s01,s02,s03]
  have classify : ∀ M : Finset (Fin 4), M.card = 2 →
      (M = {0,1} ∨ M = {0,2} ∨ M = {0,3}) ∨
      (Mᶜ = {0,1} ∨ Mᶜ = {0,2} ∨ Mᶜ = {0,3}) := by decide
  obtain ⟨L,two,left,unique⟩ := one
  refine ⟨L,two,left,fun M pos card => ?_⟩
  have same : quadMass A M = quadMass Q M := by
    rcases classify M card with h|h
    · exact mass M h
    simpa only [quadMass,compl_compl,add_comm] using mass Mᶜ h
  have posA : 0 < A.w M + A.w Mᶜ := by
    rw [← quadMass,same]
    exact add_pos_of_pos_of_nonneg pos (Q.nn _)
  rcases lt_or_ge 0 (A.w M) with h|h
  · exact unique M h card
  have other : 0 < A.w Mᶜ := by linarith only [posA,h]
  simpa only [compl_compl,or_comm] using unique Mᶜ other (by simp [card_compl,card])

variable (P : Cuts (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
include tight

theorem diagonalGap_nonneg : 0 ≤ diagonalGap P := by
  obtain ⟨Q,_,_,dom,pair⟩ := diagonal_tree P tight {0,2} (.inl rfl)
  have eq := pair 0 2
  rw [if_pos rfl] at eq
  exact eq ▸ sub_nonneg.mpr (dom {0,2})

/-- Any split of the diagonal loss can be realized by one tree with the
same full width. Triples inherit exactly half of their diagonal's charge. -/
theorem split_diagonal_tree (z : ℝ) (hz : z ∈ Set.Icc 0 1) :
    ∃ Q : Cuts (Fin 4), Q.OneBalanced ∧ width Q.w univ = width P.w univ ∧
      ∀ s, width P.w s - width Q.w s = diagonalGap P * splitCharge z s := by
  obtain ⟨A,one,totalA,_,pairA⟩ := diagonal_tree P tight {0,2} (.inl rfl)
  obtain ⟨B,_,totalB,_,pairB⟩ := diagonal_tree P tight {1,3} (.inr rfl)
  let Q : Cuts (Fin 4) :=
    { w := fun M => z * A.w M + (1-z) * B.w M
      nn := fun M => add_nonneg (mul_nonneg hz.1 (A.nn M))
        (mul_nonneg (sub_nonneg.mpr hz.2) (B.nn M))
      proper := fun M h => by simp [A.proper M h,B.proper M h] }
  have blend (s) : width Q.w s = z * width A.w s + (1-z) * width B.w s := by
    rw [width,width,width,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun M _ => ?_
    by_cases h : Cross M s <;> simp [Q,h]
  have total : width Q.w univ = width P.w univ := by rw [blend,totalA,totalB]; ring
  refine ⟨Q,?_,total,fun s => ?_⟩
  · have a (i j : Fin 4) : width A.w {i,j} = width P.w {i,j} -
        (if ({i,j} : Finset (Fin 4)) = {0,2} then diagonalGap P else 0) := by
      rw [← pairA,sub_sub_cancel]
    have b (i j : Fin 4) : width B.w {i,j} = width P.w {i,j} -
        (if ({i,j} : Finset (Fin 4)) = {1,3} then diagonalGap P else 0) := by
      rw [← pairB,sub_sub_cancel]
    apply same_direction one (totalA.trans total.symm) <;> simp +decide [blend,a,b] <;> ring
  rw [blend,splitCharge]
  linarith only [congrArg (z * ·) (diagonal_charge (.inl rfl) totalA pairA s),
    congrArg ((1-z) * ·) (diagonal_charge (.inr rfl) totalB pairB s)]

#print axioms diagonalGap_nonneg
#print axioms split_diagonal_tree
end ATG.Geo
