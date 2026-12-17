import GeoJointData
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Minimize the sum of exponentials over cut mixtures. Moving toward
a single cut is feasible even at a boundary minimum, so the derivative
in each of these directions is nonnegative. -/
namespace ATG.Geo
open Finset Real Set

variable {I J : Type} [Fintype I] [Fintype J]

/-- Right derivative test along an affine path in the exponents. -/
private theorem mass_slope (b d : I → ℝ)
    (best : ∀ x ∈ Icc (0:ℝ) 1, (∑ i, (2:ℝ) ^ b i) ≤ ∑ i, (2:ℝ) ^ (b i + x * d i)) :
    0 ≤ ∑ i, d i * (2:ℝ) ^ b i := by
  let f (x : ℝ) := ∑ i, (2:ℝ) ^ (b i + x * d i)
  have least : IsMinOn f (Icc 0 1) 0 := by
    intro x hx
    simpa only [f,zero_mul,add_zero] using best x hx
  have diff : HasDerivAt f (log 2 * ∑ i, d i * (2:ℝ) ^ b i) 0 := by
    rw [mul_sum]
    refine HasDerivAt.sum (A := fun i x => (2:ℝ) ^ (b i + x * d i)) ?_
    intro i _
    simp only [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    convert ((((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (b i)).const_mul (log 2)).exp
      using 1
    simp only [zero_mul,add_zero,one_mul]
    ring
  have dir : (1:ℝ) - 0 ∈ posTangentConeAt (Icc 0 1) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc zero_le_one])
  have h := least.localize.hasFDerivWithinAt_nonneg diff.hasDerivWithinAt dir
  apply nonneg_of_mul_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2))
  simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,
    sub_zero,one_smul] using h

/-- At a minimizing cut mixture, each pure cut scores at least as
well as the mixture against the same exponential weights. -/
theorem joint_direction (A : J → I → ℝ) {q : J → ℝ} (hq : q ∈ stdSimplex ℝ J)
    (best : ∀ r ∈ stdSimplex ℝ J, jointMass A q ≤ jointMass A r) (j : J) :
    0 ≤ ∑ i, (A j i - jointScore A q i) * (2:ℝ) ^ jointScore A q i := by
  classical
  apply mass_slope (jointScore A q) (fun i => A j i - jointScore A q i)
  intro x hx
  let v : J → ℝ := Pi.single j (1:ℝ)
  have hv : v ∈ stdSimplex ℝ J := single_mem_stdSimplex _ _
  have valid := convex_stdSimplex ℝ J hq hv (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel _ _)
  have eval (i : I) :
      jointScore A ((1-x) • q + x • v) i = jointScore A q i + x * (A j i - jointScore A q i) := by
    simp only [jointScore,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,← mul_sum]
    have vertex : ∑ a, v a * A a i = A j i := by simp [v,Pi.single_apply]
    rw [vertex]
    ring
  simpa only [jointMass,eval] using best _ valid

/-- A common minimizer exists for the entire finite cut family. -/
theorem joint_min [Nonempty J] (A : J → I → ℝ) :
    ∃ q ∈ stdSimplex ℝ J, (∀ r ∈ stdSimplex ℝ J, jointMass A q ≤ jointMass A r) ∧
      ∀ j, 0 ≤ ∑ i, (A j i - jointScore A q i) * (2:ℝ) ^ jointScore A q i := by
  classical
  have cont : Continuous (jointMass A) := by
    unfold jointMass jointScore
    simp only [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    exact continuous_finset_sum _ fun i _ => continuous_exp.comp
      (continuous_const.mul (continuous_finset_sum _ fun j _ =>
        (continuous_apply j).mul continuous_const))
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨q,hq,least⟩ := (isCompact_stdSimplex J).exists_isMinOn
    ⟨_,single_mem_stdSimplex ℝ j⟩ cont.continuousOn
  have best : ∀ r ∈ stdSimplex ℝ J, jointMass A q ≤ jointMass A r := fun _ hr => least hr
  exact ⟨q,hq,best,joint_direction A hq best⟩

#print axioms joint_direction
#print axioms joint_min
end ATG.Geo
