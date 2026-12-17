import GeoJointTarget
import GeoJointWitness

/-! The two diagonal probabilities are 32/5 times the side probabilities.
The four singleton cuts and two balanced cuts have equal surplus. -/
noncomputable section
namespace ATG.Geo.JointExample
open ATG.Partition Finset Real

def optimal : Fin 6 → ℝ := ![8/21,8/21,5/84,5/84,5/84,5/84]

theorem optimal_mem : optimal ∈ stdSimplex ℝ (Fin 6) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [optimal,Matrix.cons_val]
  · norm_num [optimal,Fin.sum_univ_succ,Matrix.cons_val]

theorem optimal_rows (j : ↥cuts) :
    entropyBits optimal + 3/2 ≤ rowSurplus (cutPayoff cuts S t S x 1) optimal j := by
  rw [rowSurplus,add_le_add_iff_left]
  obtain ⟨j,hj⟩ := j
  simp only [cuts,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [cutPayoff,Cross,S,t,x,optimal,Fin.sum_univ_succ,Matrix.cons_val] <;> norm_num

theorem optimal_entropy :
    entropyBits optimal = log (84/5) / log 2 - (16/21) * (log (32/5) / log 2) := by
  have side : log (5/84) = -log (84/5) := by
    rw [show (5:ℝ)/84 = (84/5)⁻¹ by norm_num,log_inv]
  have diagonal : log (8/21) = log (32/5) - log (84/5) := by
    rw [show (8:ℝ)/21 = (32/5)/(84/5) by norm_num,log_div (by norm_num) (by norm_num)]
  simp [entropyBits,optimal,Fin.sum_univ_succ,Matrix.cons_val,side,diagonal]
  ring

#print axioms optimal_mem
#print axioms optimal_rows
#print axioms optimal_entropy
end ATG.Geo.JointExample
