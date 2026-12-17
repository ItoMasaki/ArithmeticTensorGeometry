import GeoJointEntropy
import GeoJointMin
import GeoJointPayoff

/-! The least log-sum margin over all cut mixtures equals the largest
guaranteed row surplus over all branch distributions. Both extrema
are attained, including when the minimizing cut mixture lies on a face. -/
noncomputable section
namespace ATG.Geo
open Real Finset

variable {J I : Type} [Fintype J] [Fintype I] [Nonempty I]
    (A : J → I → ℝ) {q : J → ℝ} {p : I → ℝ}

omit [Nonempty I] in
theorem joint_average (hq : q ∈ stdSimplex ℝ J) (p : I → ℝ) :
    ∑ j, q j * rowSurplus A p j = entropyBits p + ∑ i, p i * jointScore A q i := by
  simp only [rowSurplus, mul_add, sum_add_distrib, ← sum_mul, hq.2, one_mul,
    jointScore, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- A single distribution bounds the margin of every mixture. -/
theorem joint_average_le (hq : q ∈ stdSimplex ℝ J) (hp : p ∈ stdSimplex ℝ I) :
    ∑ j, q j * rowSurplus A p j ≤ jointMargin A q := by
  rw [joint_average A hq]
  exact entropy_bits_le _ hp

theorem joint_lower (hq : q ∈ stdSimplex ℝ J) (hp : p ∈ stdSimplex ℝ I)
    {b : ℝ} (rows : ∀ j, b ≤ rowSurplus A p j) : b ≤ jointMargin A q := by
  refine le_trans (le_of_eq ?_) ((sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (rows j) (hq.1 j)).trans (joint_average_le A hq hp))
  rw [← sum_mul, hq.2, one_mul]

/-- The Gibbs weights at a minimizing mixture work simultaneously
for all rows, even for rows carrying no weight at the minimum. -/
theorem joint_optimal_rows (hq : q ∈ stdSimplex ℝ J)
    (least : ∀ r ∈ stdSimplex ℝ J, jointMass A q ≤ jointMass A r) (j : J) :
    jointMargin A q ≤ rowSurplus A (gibbsBits (jointScore A q)) j := by
  let v := jointScore A q
  have slope := joint_direction A hq least j
  have le : (∑ i, gibbsBits v i * v i) ≤ ∑ i, gibbsBits v i * A j i := by
    rw [← sub_nonneg, ← sum_sub_distrib]
    simp only [← mul_sub]
    simp only [gibbsBits,div_mul_eq_mul_div,← sum_div]
    apply div_nonneg _ (sum_nonneg fun _ _ => by positivity)
    simpa only [mul_comm,v] using slope
  exact (gibbs_bits_eq v).symm.le.trans (add_le_add_left le _)

/-- Complementary slackness on the support of a minimizing mixture. -/
theorem joint_active_eq (hq : q ∈ stdSimplex ℝ J)
    (least : ∀ r ∈ stdSimplex ℝ J, jointMass A q ≤ jointMass A r)
    (j : J) (pos : 0 < q j) :
    rowSurplus A (gibbsBits (jointScore A q)) j = jointMargin A q := by
  have rows := joint_optimal_rows A hq least
  refine le_antisymm (le_of_not_gt fun h => ?_) (rows j)
  have lt := sum_lt_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (rows i) (hq.1 i))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left h pos⟩
  rw [← sum_mul,hq.2,one_mul] at lt
  exact not_le_of_gt lt (joint_average_le A hq (gibbs_bits_mem _))

variable [Nonempty J]

/-- A minimizing cut distribution and a maximizing branch distribution
with the same value, in bits per unit of total width. -/
theorem joint_saddle :
    ∃ q ∈ stdSimplex ℝ J, ∃ p ∈ stdSimplex ℝ I,
      (∀ r ∈ stdSimplex ℝ J, jointMargin A q ≤ jointMargin A r) ∧
      (∀ j, jointMargin A q ≤ rowSurplus A p j) ∧
      (∀ j, 0 < q j → rowSurplus A p j = jointMargin A q) ∧
      ∀ u ∈ stdSimplex ℝ I, ∃ j, rowSurplus A u j ≤ jointMargin A q := by
  obtain ⟨q,hq,least,_⟩ := joint_min A
  have hp := gibbs_bits_mem (jointScore A q)
  have rows := joint_optimal_rows A hq least
  refine ⟨q,hq,_,hp,fun _ hr => joint_lower A hr hp rows,rows,
    joint_active_eq A hq least,fun u hu => ?_⟩
  obtain ⟨j,_,low⟩ := exists_min_image univ (rowSurplus A u) univ_nonempty
  exact ⟨j,joint_lower A hq hu (fun i => low i (mem_univ _))⟩

theorem joint_threshold_iff (b : ℝ) :
    (∀ q ∈ stdSimplex ℝ J, b ≤ jointMargin A q) ↔
      ∃ p ∈ stdSimplex ℝ I, ∀ j, b ≤ rowSurplus A p j := by
  constructor
  · obtain ⟨q,hq,p,hp,_,rows,_⟩ := joint_saddle A
    exact fun h => ⟨p,hp,fun j => (h q hq).trans (rows j)⟩
  rintro ⟨p,hp,rows⟩ q hq
  exact joint_lower A hq hp rows

#print axioms joint_average
#print axioms joint_average_le
#print axioms joint_lower
#print axioms joint_optimal_rows
#print axioms joint_active_eq
#print axioms joint_saddle
#print axioms joint_threshold_iff
end ATG.Geo
