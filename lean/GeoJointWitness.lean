import GeoJointNetwork
import GeoJointPayoff
import GeoJointEntropy

/-! A single nonuniform supply distribution pays the six-pair demand
across all seven cuts. Equal branch probabilities fail on the cut 01|23. -/
noncomputable section
namespace ATG.Geo.JointExample
open ATG.Partition Finset Real

/-- Half the mass goes to the two diagonal branches and half to the four sides. -/
def witness : Fin 6 → ℝ := ![1/4,1/4,1/8,1/8,1/8,1/8]

theorem witness_mem : witness ∈ stdSimplex ℝ (Fin 6) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [witness,Matrix.cons_val]
  · norm_num [witness,Fin.sum_univ_succ,Matrix.cons_val]

private theorem log_eight : log 8 = 3 * log 2 := by
  rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
  norm_num

theorem witness_entropy : entropyBits witness = 5/2 := by
  have four : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  unfold entropyBits
  rw [div_eq_iff (log_pos (by norm_num : (1:ℝ)<2)).ne']
  simp [witness,Fin.sum_univ_succ,Matrix.cons_val,one_div,log_inv,four,log_eight]
  ring

theorem witness_slack (j : ↥cuts) :
    5/4 ≤ rowSurplus (cutPayoff cuts S t S x 1) witness j := by
  rw [rowSurplus,witness_entropy]
  obtain ⟨j,hj⟩ := j
  simp only [cuts,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [cutPayoff,Cross,S,t,x,witness,Fin.sum_univ_succ,Matrix.cons_val] <;> norm_num

theorem witness_cover : JointCover (cutPayoff cuts S t S x 1) witness :=
  ⟨witness_mem,fun j => le_trans (by norm_num) (witness_slack j)⟩

theorem uniform_fails : ¬ JointCover (cutPayoff cuts S t S x 1) (fun _ => 1/6) := by
  intro h
  have ent := entropy_bits_le (fun _ => 0) h.1
  simp only [mul_zero,sum_const_zero,add_zero,rpow_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one] at ent
  have small : log 6 / log 2 < 3 := by
    apply (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    rw [← log_eight]
    exact log_lt_log (by norm_num) (by norm_num)
  have pay := h.2 ⟨{0,1},by decide⟩
  simp +decide [rowSurplus,cutPayoff,Cross,S,t,x,Fin.sum_univ_succ,Matrix.cons_val] at pay
  linarith only [pay,ent,small]

#print axioms witness_mem
#print axioms witness_entropy
#print axioms witness_slack
#print axioms witness_cover
#print axioms uniform_fails
end ATG.Geo.JointExample
