import GeoQuadBoundary

/-! The 3 by 4 Euclidean rectangle has width seven and diagonal gap two. -/
noncomputable section
namespace ATG.Geo.DualExample
open Finset

def rect : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0,0],!₂[3,0],!₂[3,4],!₂[0,4]]

/-- The two diagonals meet at the common midpoint. The resulting cut
measure realizes the Euclidean widths on all nonempty supports. -/
theorem rectangle :
    ∃ P : Cuts (Fin 4),
      (∀ s hs, width P.w s = hilbertWidth s hs rect) ∧
      (2 * width P.w univ =
        width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0}) ∧
      width P.w univ = 7 ∧ diagonalGap P = 2 ∧
      width P.w {0,2} = 5 ∧ width P.w {1,3} = 5 ∧
      width P.w {0,1} = 3 ∧ width P.w {0,3} = 4 := by
  obtain ⟨P,w,pairs⟩ := hilbert_cuts rect
  have tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0} := by
    rw [w univ univ_nonempty,pairs,pairs,pairs,pairs]
    apply hilbert_cycle
    refine ⟨1/2,1/2,by norm_num,by norm_num,?_⟩
    simp only [rect,Matrix.cons_val]
    ext i
    fin_cases i <;> norm_num [WithLp.equiv_symm_pi_apply]
  have lengths : width P.w {0,1} = 3 ∧ width P.w {1,2} = 4 ∧
      width P.w {2,3} = 3 ∧ width P.w {0,3} = 4 ∧
      width P.w {0,2} = 5 ∧ width P.w {1,3} = 5 := by
    simp only [pairs,EuclideanSpace.dist_eq,Fin.sum_univ_two,rect,Matrix.cons_val,
      WithLp.equiv_symm_pi_apply]
    norm_num [Real.dist_eq,Real.sqrt_eq_iff_mul_self_eq_of_pos]
  obtain ⟨e01,e12,e23,e03,e02,e13⟩ := lengths
  refine ⟨P,w,tight,?_,?_,e02,e13,e01,e03⟩
  · rw [pair_comm 3 0,e01,e12,e23,e03] at tight
    linarith only [tight]
  norm_num [diagonalGap,e02,e13,e01,e23,e03,e12]

#print axioms rectangle
end ATG.Geo.DualExample
