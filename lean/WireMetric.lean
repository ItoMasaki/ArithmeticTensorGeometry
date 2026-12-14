import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Metric extension for a fixed finite tensor. The input is a real-valued
evaluation on placements satisfying the transport estimate. The proof
extends that estimate and evaluation, independently of any spectral laws
relating evaluations of different tensors. -/
noncomputable section
namespace ATG.Wire
open UniformSpace Finset

variable {ι X : Type} [Fintype ι] [PseudoMetricSpace X]

def Transport (w : ι → ℝ) (H : (ι → X) → ℝ) : Prop :=
  ∀ x y, |H x - H y| ≤ ∑ i, dist (x i) (y i) * w i

/-- Apply a directed transport inequality in both directions. -/
theorem transport_of_le {w : ι → ℝ} {H : (ι → X) → ℝ}
    (h : ∀ x y, H x ≤ H y + ∑ i, dist (x i) (y i) * w i) : Transport w H := by
  intro x y
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (h x y), sub_le_iff_le_add'.mpr ?_⟩
  simpa only [dist_comm] using h y x

theorem transport_uniform {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {H : (ι → X) → ℝ} (h : Transport w H) : UniformContinuous H := by
  let K : NNReal := ⟨∑ i, w i, sum_nonneg fun i _ => hw i⟩
  apply LipschitzWith.uniformContinuous (K := K)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  change |H x - H y| ≤ (∑ i, w i) * dist x y
  rw [mul_comm, mul_sum]
  exact (h x y).trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (dist_le_pi_dist x y i) (hw i))

def completed (x : ι → X) : ι → Completion X := fun i => ↑(x i)

theorem completed_isometry : Isometry (completed (ι := ι) (X := X)) := by
  apply Isometry.of_dist_eq
  intro x y
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
    ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
  · simpa only [completed, Completion.dist_eq] using dist_le_pi_dist x y i
  · simpa only [completed, Completion.dist_eq] using dist_le_pi_dist (completed x) (completed y) i

omit [Fintype ι] in
theorem completed_dense : DenseRange (completed (ι := ι) (X := X)) :=
  DenseRange.piMap (f := fun _ : ι => ((↑) : X → Completion X)) fun _ =>
    Completion.denseRange_coe

/-- Uniqueness among *all* continuous extensions. The new evaluation
satisfies the original coordinatewise estimate, even for zero weights. -/
theorem completion_extension {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {H : (ι → X) → ℝ} (h : Transport w H) :
    ∃ G : (ι → Completion X) → ℝ, Continuous G ∧
      (∀ x, G (completed x) = H x) ∧ Transport w G ∧
      ∀ G' : (ι → Completion X) → ℝ, Continuous G' →
        (∀ x, G' (completed x) = H x) → G' = G := by
  have he := (completed_isometry (ι := ι) (X := X)).isUniformInducing
  have hd := completed_dense (ι := ι) (X := X)
  have hu := transport_uniform hw h
  let G := (he.isDenseInducing hd).extend H
  have hc : Continuous G := (uniformContinuous_uniformly_extend he hd hu).continuous
  have hg : ∀ x, G (completed x) = H x := uniformly_extend_of_ind he hd hu
  refine ⟨G, hc, hg, ?_, fun _ hc' hg' => (uniformly_extend_unique he hd hg' hc').symm⟩
  intro x y
  refine hd.induction_on₂ (p := fun x y => |G x - G y| ≤ ∑ i, dist (x i) (y i) * w i)
    ?_ ?_ x y
  · apply isClosed_le
    · exact ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs
    · exact continuous_finset_sum _ fun i _ =>
        (((continuous_apply i).comp continuous_fst).dist
          ((continuous_apply i).comp continuous_snd)).mul continuous_const
  · intro a b
    rw [hg, hg]
    simpa only [completed, Completion.dist_eq] using h a b

/-- Dimension weights, measured in bits. -/
def dimBits (d : ι → ℕ) (i : ι) : ℝ := Real.log (d i) / Real.log 2

omit [Fintype ι] in
theorem dimBits_nonneg (d : ι → ℕ) (i : ι) : 0 ≤ dimBits d i :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- Directed transport of the tensor from y to x suffices. -/
theorem tensor_extension (d : ι → ℕ) {H : (ι → X) → ℝ}
    (move : ∀ x y, H x ≤ H y + ∑ i, dist (x i) (y i) * dimBits d i) :
    ∃ G : (ι → Completion X) → ℝ, Continuous G ∧
      (∀ x, G (completed x) = H x) ∧ Transport (dimBits d) G ∧
      ∀ G' : (ι → Completion X) → ℝ, Continuous G' →
        (∀ x, G' (completed x) = H x) → G' = G :=
  completion_extension (dimBits_nonneg d) (transport_of_le move)

#print axioms transport_of_le
#print axioms transport_uniform
#print axioms completed_isometry
#print axioms completed_dense
#print axioms completion_extension
#print axioms tensor_extension
end ATG.Wire
