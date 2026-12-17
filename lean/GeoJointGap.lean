import GeoDualCertificate
import GeoDualRectangle
import GeoJointNetwork

/-! All six edge branches are active on the 3 by 4 rectangle. The
optimal split still leaves the diagonal certificate above the original
price. The network comparison itself continues to hold. -/
noncomputable section
namespace ATG.Geo.JointExample
open ATG.Precision Finset

def W : Fin 6 → ℝ := ![5,5,3,3,4,4]

theorem rectangle_widths :
    (∀ i, hilbertWidth (S i) (by fin_cases i <;> decide) DualExample.rect = W i) ∧
    hilbertWidth univ univ_nonempty DualExample.rect = 7 := by
  obtain ⟨P,w,_,scale,_⟩ := DualExample.rectangle
  obtain ⟨Q,v,pairs⟩ := hilbert_cuts DualExample.rect
  refine ⟨fun i => ?_,(w univ univ_nonempty).symm.trans scale⟩
  simp only [← v]
  fin_cases i <;>
    simp only [S,W,Fin.reduceFinMk,Matrix.cons_val,pairs,EuclideanSpace.dist_eq,
      Fin.sum_univ_two,DualExample.rect,WithLp.equiv_symm_pi_apply] <;>
    norm_num [Real.dist_eq,Real.sqrt_eq_iff_mul_self_eq_of_pos]

private theorem loads :
    diagonalLoad {0,2} S t = 8 ∧ diagonalLoad {1,3} S t = 8 := by
  simp +decide [diagonalLoad,diagonalCount,Fin.sum_univ_succ,S,t,Matrix.cons_val]

private theorem data :
    (fun i => (x i : ℝ) * W i) = ![105,105,63,63,84,84] ∧
    diagonalShift 2 {0,2} S t S x = ![-26,16,16,16,16,16] ∧
    diagonalShift 2 {1,3} S t S x = ![16,-26,16,16,16,16] := by
  obtain ⟨a,b⟩ := loads
  unfold S at a b
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp +decide [diagonalShift,a,b,x,W,S,diagonalCount,Matrix.cons_val] <;> norm_num

theorem midpoint_minimizes (z : ℝ) :
    splitMass W 7 2 S t S x (1/2) ≤ splitMass W 7 2 S t S x z := by
  obtain ⟨w,d,f⟩ := data
  rw [splitMass,w,d,f]
  apply interpolatedMass_midpoint _ _ _ _ (Equiv.swap 0 1) _ _ _ z <;>
    intro i <;> fin_cases i <;> simp +decide [Equiv.swap_apply_def]

theorem masses :
    originalMass W 7 x = 74752 ∧
    splitMass W 7 2 S t S x (1/2) = 17408 * (2:ℝ) ^ (16/7:ℝ) := by
  constructor
  · rw [originalMass,data.1]
    norm_num [dualMass,Fin.sum_univ_succ,Matrix.cons_val]
  have widths : (fun i => (x i : ℝ) * (W i - 2 * splitCharge (1/2) (S i))) =
      ![84,84,63,63,84,84] := by
    funext i
    fin_cases i <;> simp +decide [x,W,S,splitCharge,diagonalCount,Matrix.cons_val] <;> norm_num
  rw [splitMass_eq,widths,splitLoad,loads.1,loads.2]
  unfold dualMass
  simp_rw [add_div, Real.rpow_add (by norm_num : (0:ℝ) < 2), ← sum_mul]
  norm_num [Fin.sum_univ_succ,Matrix.cons_val]

private theorem exponent : 9/2 < (2:ℝ) ^ (16/7:ℝ) := by
  by_contra! h
  have pow := pow_le_pow_left₀ (by positivity) h 7
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at pow
  norm_num at pow

/-- Neither an endpoint nor an interior split proves the unpenalized
price inequality for these loads. -/
theorem split_fails (z : ℝ) : sumPrice W x 7 + 7 < splitQuote W 7 2 S t S x 1 z := by
  have h : originalMass W 7 x < splitMass W 7 2 S t S x z := by
    refine lt_of_lt_of_le ?_ (midpoint_minimizes z)
    rw [masses.1,masses.2]
    linarith only [exponent]
  have le := mt (splitQuote_le_iff (k := 1) (by norm_num : (0:ℝ) < 7)).mp (not_le_of_gt h)
  simpa only [Nat.cast_one,one_mul] using lt_of_not_ge le

/-- At the actual rectangle widths every split exceeds the original
quote, even though the underlying selector network realizes the target. -/
theorem rectangle_split_fails :
    ∃ P : Cuts (Fin 4),
      (∀ s hs, width P.w s = hilbertWidth s hs DualExample.rect) ∧
      diagonalGap P = 2 ∧
      ∀ z, P.quoteSupply S x 1 <
        splitQuote (fun i => width P.w (S i)) (width P.w univ) (diagonalGap P) S t S x 1 z := by
  obtain ⟨P,w,_,scale,gap,_⟩ := DualExample.rectangle
  have same : (fun i => width P.w (S i)) = W :=
    funext fun i => (w _ (by fin_cases i <;> decide)).trans (rectangle_widths.1 i)
  refine ⟨P,w,gap,fun z => ?_⟩
  rw [Cuts.quoteSupply,same,scale,gap,Nat.cast_one,one_mul]
  exact split_fails z

#print axioms rectangle_widths
#print axioms midpoint_minimizes
#print axioms masses
#print axioms split_fails
#print axioms rectangle_split_fails
end ATG.Geo.JointExample
