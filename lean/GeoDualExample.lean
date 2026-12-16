import GeoDualCertificate
import GeoDualRectangle
import GeoDualNetwork

/-! A 3 by 4 rectangle with two seven-bit demands and a four-branch
supply. The endpoint certificates fail at both ends. Equal sharing
minimizes the corrected price and proves the exact inequality. -/
noncomputable section
namespace ATG.Geo.DualExample
open ATG.ModOrder ATG.Precision Finset

def W : Fin 4 → ℝ := ![5,5,3,4]

theorem loads : diagonalLoad {0,2} T t = 7 ∧ diagonalLoad {1,3} T t = 7 := by
  simp +decide [diagonalLoad,diagonalCount,Fin.sum_univ_two,T,t,Matrix.cons_val]

private theorem data :
    (fun i => (x i : ℝ) * W i) = ![105,105,21,28] ∧
    diagonalShift 2 {0,2} T t S x = ![-28,14,14,14] ∧
    diagonalShift 2 {1,3} T t S x = ![14,-28,14,14] := by
  obtain ⟨a,b⟩ := loads
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp +decide [diagonalShift,a,b,x,W,S,diagonalCount,Matrix.cons_val] <;> norm_num

theorem masses :
    originalMass W 7 x = 65560 ∧ splitMass W 7 2 T t S x 0 = 133216 ∧
    splitMass W 7 2 T t S x 1 = 133216 ∧ splitMass W 7 2 T t S x (1/2) = 32864 := by
  obtain ⟨w,d,f⟩ := data
  simp only [originalMass,splitMass,w,d,f]
  unfold interpolatedMass dualMass
  norm_num [Fin.sum_univ_succ,Matrix.cons_val]

theorem midpoint_minimizes (z : ℝ) :
    splitQuote W 7 2 T t S x 1 (1/2) ≤ splitQuote W 7 2 T t S x 1 z := by
  apply splitQuote_mono (by norm_num)
  obtain ⟨w,d,f⟩ := data
  rw [splitMass,w,d,f]
  apply interpolatedMass_midpoint _ _ _ _ (Equiv.swap 0 1) _ _ _ z <;>
    intro i <;> fin_cases i <;> simp +decide [Equiv.swap_apply_def]

/-- The strict inequalities are about certificates for this comparison.
The underlying modular comparison is witnessed by a separate network. -/
theorem interior_certificate :
    splitQuote W 7 2 T t S x 1 (1/2) < sumPrice W x 7 + 7 ∧
    sumPrice W x 7 + 7 < splitQuote W 7 2 T t S x 1 0 ∧
    sumPrice W x 7 + 7 < splitQuote W 7 2 T t S x 1 1 := by
  obtain ⟨m,l,r,c⟩ := masses
  have h : (0:ℝ) < 7 := by norm_num
  have two : Real.log 2 > 0 := Real.log_pos (by norm_num)
  have orig : sumPrice W x 7 = 7 * (Real.log 65560 / Real.log 2) :=
    by unfold originalMass at m; simpa only [add_zero,m] using sumPrice_add_eq h W x 0
  simp only [splitQuote_eq h,orig,l,r,c,Nat.cast_one,one_mul,add_lt_add_iff_right,
    mul_lt_mul_iff_of_pos_left h,div_lt_div_iff_of_pos_right two]
  constructor
  · exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨Real.log_lt_log (by norm_num) (by norm_num),Real.log_lt_log (by norm_num) (by norm_num)⟩

/-- Verify geometry, modular comparison and price for the same menu. -/
theorem rectangle_comparison :
    target T t ≤ supply S x 1 ∧
    (∑ a, (t a : ℝ) * hilbertWidth (T a) (by fin_cases a <;> decide) rect) ≤
      sumPrice (fun i => hilbertWidth (S i) (by fin_cases i <;> decide) rect) x
        (hilbertWidth univ univ_nonempty rect) + hilbertWidth univ univ_nonempty rect := by
  obtain ⟨P,w,tight,scale,gap,a,b,c,d⟩ := rectangle
  have widths : (fun i => width P.w (S i)) = W := by
    funext i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  refine ⟨comparison,?_⟩
  have cert : splitMass W 7 2 T t S x (1/2) ≤ originalMass W 7 x := by
    rw [masses.2.2.2,masses.1]
    norm_num
  have exactPrice := four_split_exact P tight (show (1/2:ℝ) ∈ Set.Icc 0 1 by
    constructor <;> norm_num) (by rw [widths,scale,gap]; exact cert) comparison
  simpa only [Cuts.quoteSupply,← w,Nat.cast_one,one_mul] using exactPrice

#print axioms loads
#print axioms masses
#print axioms midpoint_minimizes
#print axioms interior_certificate
#print axioms rectangle_comparison
end ATG.Geo.DualExample
