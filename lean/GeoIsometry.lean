import GeoNormal
import GeoConvex

/-! The joint Gaussian projection law depends only on the Gram matrix.
After translating one labeled point to zero, the distances determine
this matrix, even when the ambient spaces have different dimensions. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory Finset
open scoped InnerProductSpace

variable {ι E F : Type} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

private def jointProj (p : ι → E) (z : E) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.measurableEquiv ι).symm (fun i => ⟪z,p i⟫_ℝ)

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem jointProj_measurable (p : ι → E) : Measurable (jointProj p) :=
  (EuclideanSpace.measurableEquiv ι).symm.measurable.comp
    (measurable_pi_lambda _ fun _ => (continuous_id.inner continuous_const).measurable)

private theorem jointProj_char (p : ι → E) (t : EuclideanSpace ℝ ι) :
    charFun ((normalLaw E).map (jointProj p)) t =
      Complex.exp (-((∑ i, ∑ j, t i * (t j * ⟪p j,p i⟫_ℝ) : ℝ) : ℂ) / 2) := by
  have eq : charFun ((normalLaw E).map (jointProj p)) t =
      charFun (normalLaw E) (∑ i, t i • p i) := by
    rw [charFun_apply,charFun_apply,
      integral_map (jointProj_measurable p).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have pair : ⟪jointProj p z,t⟫_ℝ = ⟪z,∑ i, t i • p i⟫_ℝ := by
      rw [PiLp.inner_apply,inner_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right]
      change ⟪⟪z,p i⟫_ℝ,t i⟫_ℝ = _
      simp
    simp only [pair]
  rw [eq,normal_char,← Complex.ofReal_pow,← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]

private theorem meanWidth_gram (s : Finset ι) (hs : s.Nonempty) (p : ι → E) (q : ι → F)
    (h : ∀ i j, ⟪p i,p j⟫_ℝ = ⟪q i,q j⟫_ℝ) :
    meanWidth (normalLaw E) (Real.sqrt (2*Real.pi)) s hs p =
      meanWidth (normalLaw F) (Real.sqrt (2*Real.pi)) s hs q := by
  have eq : (normalLaw E).map (jointProj p) = (normalLaw F).map (jointProj q) := by
    apply Measure.ext_of_charFun
    funext t
    rw [jointProj_char,jointProj_char]
    simp only [h]
  let score : EuclideanSpace ℝ ι → ℝ := fun z => s.sup' hs (fun i => z i)
  have measurable : Measurable score := by
    have e : score = s.sup' hs (fun i z => z i) := by
      funext z
      rw [Finset.sup'_apply]
    rw [e]
    exact Finset.measurable_sup' hs (fun i _ => (EuclideanSpace.proj i).continuous.measurable)
  have result := congrArg (fun μ => ∫ z, score z ∂μ) eq
  dsimp only at result
  rw [integral_map (jointProj_measurable p).aemeasurable measurable.aestronglyMeasurable,
      integral_map (jointProj_measurable q).aemeasurable measurable.aestronglyMeasurable] at result
  exact congrArg ((Real.sqrt (2*Real.pi)) * ·) result

theorem meanWidth_congr (s : Finset ι) (hs : s.Nonempty) (p : ι → E) (q : ι → F)
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    meanWidth (normalLaw E) (Real.sqrt (2*Real.pi)) s hs p =
      meanWidth (normalLaw F) (Real.sqrt (2*Real.pi)) s hs q := by
  obtain ⟨a,_⟩ := hs
  rw [← meanWidth_translate _ _ _ _ normal_integrable normal_neg p (-p a),
      ← meanWidth_translate _ _ _ _ normal_integrable normal_neg q (-q a)]
  apply meanWidth_gram
  intro i j
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    ← sub_eq_add_neg,sub_sub_sub_cancel_right,← dist_eq_norm,h]

#print axioms meanWidth_congr
end ATG.Geo
