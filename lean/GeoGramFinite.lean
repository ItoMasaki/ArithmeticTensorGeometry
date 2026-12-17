import GeoJointDuality

/-! Uniform approximation of the joint margin by finitely many branch
distributions. Each cut mixture determines a Gibbs distribution whose
linear lower bound agrees with the margin at that mixture. -/
namespace ATG.Geo
open Finset Real

variable {J I : Type} [Fintype J] [Fintype I] [Nonempty I]

theorem joint_margin_continuous (A : J → I → ℝ) : Continuous (jointMargin A) := by
  have pos (q : J → ℝ) : 0 < jointMass A q :=
    sum_pos (fun _ _ => rpow_pos_of_pos (by norm_num) _) univ_nonempty
  have cont : Continuous (jointMass A) := by
    unfold jointMass jointScore
    simp only [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    fun_prop
  exact (cont.log (fun q => (pos q).ne')).div_const _

/-- A finite set of Gibbs distributions suffices simultaneously for
all cut mixtures, with any prescribed positive additive tolerance. -/
theorem joint_finite_approx (A : J → I → ℝ) (ε : ℝ) (pos : 0 < ε) :
    ∃ F : Finset (I → ℝ), (∀ p ∈ F, p ∈ stdSimplex ℝ I) ∧
      ∀ q ∈ stdSimplex ℝ J, ∃ p ∈ F, jointMargin A q - ε ≤ ∑ j, q j * rowSurplus A p j := by
  classical
  let p (r : J → ℝ) := gibbsBits (jointScore A r)
  let U (r : J → ℝ) := {q : J → ℝ | jointMargin A q - ε < ∑ j, q j * rowSurplus A (p r) j}
  have opened (r) : IsOpen (U r) :=
    isOpen_lt ((joint_margin_continuous A).sub continuous_const)
      (continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const)
  have cover : stdSimplex ℝ J ⊆ ⋃ r, U r := by
    intro q hq
    refine Set.mem_iUnion.mpr ⟨q,?_⟩
    change jointMargin A q - ε < ∑ j, q j * rowSurplus A (gibbsBits (jointScore A q)) j
    rw [joint_average A hq,gibbs_bits_eq]
    exact sub_lt_self _ pos
  obtain ⟨T,ht⟩ := (isCompact_stdSimplex J).elim_finite_subcover U opened cover
  refine ⟨T.image p,?_,?_⟩
  · intro u hu
    obtain ⟨r,_,rfl⟩ := mem_image.mp hu
    exact gibbs_bits_mem _
  · intro q hq
    obtain ⟨r,hr,h⟩ := Set.mem_iUnion₂.mp (ht hq)
    exact ⟨p r,mem_image_of_mem p hr,le_of_lt h⟩

#print axioms joint_margin_continuous
#print axioms joint_finite_approx
end ATG.Geo
