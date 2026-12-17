import GeoJointGap
import GeoJointWitness
import GeoJointTarget
import GeoJointFaces

/-! The six-edge network has a positive common margin on all seven
directions. The Clifford network separates the three individual
five-direction certificates from a single simultaneous certificate. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Partition Finset

namespace JointExample

theorem all_cut_slack (P : Cuts (Fin 4)) :
    (∑ i, (t i : ℝ) * width P.w (S i)) + width P.w univ * (5/4) ≤ P.quoteSupply S x 1 := by
  rw [add_comm]
  exact le_sub_iff_add_le.mp (four_joint_bound P witness_mem witness_slack)

/-- The same geometry and network witness both the certified margin
and the failure of every diagonal split to give the original price. -/
theorem rectangle_separation :
    target S t ≤ supply S x 1 ∧
    ∃ P : Cuts (Fin 4),
      (∀ s hs, width P.w s = hilbertWidth s hs DualExample.rect) ∧
      width P.w univ = 7 ∧ diagonalGap P = 2 ∧
      (∑ i, (t i : ℝ) * width P.w (S i)) = 94 ∧
      94 + 35/4 ≤ P.quoteSupply S x 1 ∧
      ∀ z, P.quoteSupply S x 1 <
        splitQuote (fun i => width P.w (S i)) (width P.w univ) (diagonalGap P) S t S x 1 z := by
  obtain ⟨P,w,gap,fails⟩ := rectangle_split_fails
  have scale := (w univ univ_nonempty).trans rectangle_widths.2
  have same (i : Fin 6) : width P.w (S i) = W i :=
    (w _ (by fin_cases i <;> decide)).trans (rectangle_widths.1 i)
  have demand : (∑ i, (t i : ℝ) * width P.w (S i)) = 94 := by
    norm_num [same,Fin.sum_univ_succ,t,W,Matrix.cons_val]
  refine ⟨comparison,P,w,scale,gap,demand,?_,fails⟩
  rw [← demand,show (35:ℝ)/4 = width P.w univ * (5/4) by rw [scale]; norm_num]
  exact all_cut_slack P

#print axioms all_cut_slack
#print axioms rectangle_separation
end JointExample

namespace Clifford

/-- Each choice of one balanced direction works with all four singleton
cuts. No distribution can satisfy the three choices simultaneously. -/
theorem square_faces_not_joint :
    (∀ L : Finset (Fin 4), L.card = 2 → 0 ∈ L →
      ∃ p ∈ stdSimplex ℝ (Fin 6), ∀ j : ↥cuts, j.val.card = 1 ∨ j.val = L →
        0 ≤ rowSurplus (cutPayoff cuts S t S x 1) p j) ∧
    ¬ ∃ p, JointCover (cutPayoff cuts S t S x 1) p := by
  refine ⟨fun L two left => four_joint_face L two left square_comparison,?_⟩
  intro cover
  exact (not_le_of_gt square_gap) (four_joint_iff.mpr cover square)

#print axioms square_faces_not_joint
end Clifford
end ATG.Geo
