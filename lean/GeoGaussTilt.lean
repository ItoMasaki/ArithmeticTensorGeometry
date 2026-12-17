import GeoNormal

/-! Differentiation under translation of the standard Gaussian.
Moving the density to a fixed domain avoids regularity assumptions
on the boundary of the event. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory
open scoped InnerProductSpace ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normal_shift_integral (f : E → ℝ) (p : E) (t : ℝ) :
    (∫ z, f (z + t • p) ∂normalLaw E) =
      ∫ z, Real.exp (t * ⟪z,p⟫_ℝ - t^2 * ‖p‖^2 / 2) * f z ∂normalLaw E := by
  rw [normalLaw,integral_smul_measure,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  rw [← integral_add_right_eq_self _ (-(t • p))]
  apply integral_congr_ae
  filter_upwards with z
  rw [← sub_eq_add_neg,sub_add_cancel,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← Real.exp_add,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  congr 2
  ring

private theorem integrable_normal_exp (p : E) (t : ℝ) :
    Integrable (fun z => Real.exp (t * ⟪z,p⟫_ℝ)) (normalLaw E) := by
  by_contra hn
  have eq := normal_shift_integral (fun _ => 1) p t
  simp only [mul_one,sub_eq_add_neg,Real.exp_add,integral_mul_const,integral_undef hn] at eq
  simp at eq

private theorem tilt_bound (x a t : ℝ) (ha : 0 ≤ a) (ht : |t| ≤ 1) :
    ‖Real.exp (t * x - t^2 * a / 2) * (x - t * a)‖ ≤
      (Real.exp (2*x) + Real.exp (-2*x)) * (1+a) := by
  have htx : t*x ≤ |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht
  have hx : |x - t*a| ≤ |x| + a := by
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_of_le_one_left ha ht
  have hxa : |x| + a ≤ Real.exp |x| * (1+a) := by
    have he := Real.add_one_le_exp |x|
    nlinarith [mul_nonneg ha (abs_nonneg x)]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp |x| * (Real.exp |x| * (1+a)) :=
      mul_le_mul (Real.exp_le_exp.mpr ((sub_le_self _ (by positivity)).trans htx))
        (hx.trans hxa) (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp |2*x| * (1+a) := by
      rw [← mul_assoc,← Real.exp_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),two_mul]
    _ ≤ _ := by
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_right (Real.exp_abs_le _) (by positivity)

theorem normal_shift_deriv (A : Set E) (hA : MeasurableSet A) (p : E) :
    HasDerivAt (fun t : ℝ => ∫ z, A.indicator (fun _ => (1:ℝ)) (z + t • p) ∂normalLaw E)
      (∫ z in A, ⟪z,p⟫_ℝ ∂normalLaw E) 0 := by
  let F (t : ℝ) (z : E) := Real.exp (t * ⟪z,p⟫_ℝ - t^2 * ‖p‖^2 / 2)
  let F' (t : ℝ) (z : E) := F t z * (⟪z,p⟫_ℝ - t * ‖p‖^2)
  have shift (t : ℝ) : (∫ z, A.indicator (fun _ => (1:ℝ)) (z + t • p) ∂normalLaw E) =
      ∫ z in A, F t z ∂normalLaw E := by
    rw [normal_shift_integral,← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ A <;> simp [hz,F]
  simp_rw [shift]
  have hi := ((integrable_normal_exp p 2).add (integrable_normal_exp p (-2))).mul_const (1+‖p‖^2)
  have d : HasDerivAt (fun t => ∫ z in A, F t z ∂normalLaw E)
      (∫ z in A, F' 0 z ∂normalLaw E) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (by norm_num : (0:ℝ) < 1) ?_ ?_ ?_ ?_ hi.restrict ?_).2
    · exact Filter.Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by unfold F; fun_prop)
    · simp [F]
    · unfold F' F
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards with z
      intro t ht
      exact tilt_bound _ _ _ (sq_nonneg _) (by
        simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le)
    · filter_upwards with z
      intro t _
      have h := hasDerivAt_id' t
      convert ((h.mul_const ⟪z,p⟫_ℝ).sub
        (((h.pow 2).mul_const (‖p‖^2)).div_const 2)).exp using 1
      dsimp only [F',F]
      norm_num
      ring
  simpa [F',F] using d

#print axioms normal_shift_deriv
end ATG.Geo
