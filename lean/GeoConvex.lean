import GeoEuclidean

/-! Metric and convexity laws for the mean width of one shared label.
The placement varies simultaneously at every site of its support. -/
noncomputable section
namespace ATG.Geo
open Finset MeasureTheory
open scoped InnerProductSpace

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (c : ℝ) (s : Finset ι) (hs : s.Nonempty)

def meanWidth (p : ι → E) : ℝ := c * ∫ z, support p s hs z ∂μ

theorem meanWidth_smul (p : ι → E) (a : ℝ) (ha : 0 ≤ a) :
    meanWidth μ c s hs (a • p) = a * meanWidth μ c s hs p := by
  have eq (z : E) : support (a • p) s hs z = a * support p s hs z := by
    unfold support
    simp only [Pi.smul_apply,real_inner_smul_right]
    apply le_antisymm
    · exact sup'_le _ _ (fun i hi => mul_le_mul_of_nonneg_left (le_sup' (fun j => ⟪z,p j⟫_ℝ) hi) ha)
    · obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup' hs (fun i => ⟪z,p i⟫_ℝ)
      rw [eq]
      exact le_sup' (fun j => a * ⟪z,p j⟫_ℝ) hi
  simp only [meanWidth,eq,integral_const_mul]
  ring

variable (hc : 0 ≤ c) (int : ∀ v : E, Integrable (fun z => ⟪z,v⟫_ℝ) μ)

include int in
theorem integrable_support (p : ι → E) : Integrable (support p s hs) μ :=
  integrable_sup μ (fun z i => ⟪z,p i⟫_ℝ) (fun i => int (p i)) s hs

include hc int in
theorem meanWidth_add_le (p q : ι → E) :
    meanWidth μ c s hs (p+q) ≤ meanWidth μ c s hs p + meanWidth μ c s hs q := by
  have point (z : E) : support (p+q) s hs z ≤ support p s hs z + support q s hs z := by
    refine sup'_le _ _ fun i hi => ?_
    rw [Pi.add_apply,inner_add_right]
    exact add_le_add (le_sup' (fun j => ⟪z,p j⟫_ℝ) hi) (le_sup' (fun j => ⟪z,q j⟫_ℝ) hi)
  rw [meanWidth,meanWidth,meanWidth,← mul_add,← integral_add
    (integrable_support μ s hs int p) (integrable_support μ s hs int q)]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_support μ s hs int (p+q))
    ((integrable_support μ s hs int p).add (integrable_support μ s hs int q)) point) hc

include hc int in
theorem meanWidth_convex : ConvexOn ℝ Set.univ (meanWidth μ c s hs) := by
  refine ⟨convex_univ,fun p _ q _ a b ha hb _ => ?_⟩
  rw [smul_eq_mul,smul_eq_mul,← meanWidth_smul μ c s hs p a ha,← meanWidth_smul μ c s hs q b hb]
  exact meanWidth_add_le μ c s hs hc int _ _

variable [BorelSpace E] (neg : MeasurePreserving (fun z : E => -z) μ μ)

include neg in
private theorem projection_zero (v : E) : (∫ z, ⟪z,v⟫_ℝ ∂μ) = 0 := by
  let e := (LinearIsometryEquiv.neg ℝ (E := E)).toMeasurableEquiv
  have he : MeasurePreserving e μ μ := neg
  have h := he.integral_comp' (fun z => ⟪z,v⟫_ℝ)
  change (∫ z, ⟪-z,v⟫_ℝ ∂μ) = _ at h
  simp only [inner_neg_left,integral_neg] at h
  linarith

include int neg in
theorem meanWidth_translate (p : ι → E) (v : E) :
    meanWidth μ c s hs (fun i => p i + v) = meanWidth μ c s hs p := by
  have eq (z : E) : support (fun i => p i + v) s hs z = support p s hs z + ⟪z,v⟫_ℝ := by
    unfold support
    simp only [inner_add_right]
    apply le_antisymm
    · exact sup'_le _ _ (fun i hi => add_le_add_right (le_sup' (fun j => ⟪z,p j⟫_ℝ) hi) _)
    · obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup' hs (fun i => ⟪z,p i⟫_ℝ)
      rw [eq]
      exact le_sup' (fun j => ⟪z,p j⟫_ℝ + ⟪z,v⟫_ℝ) hi
  simp only [meanWidth,eq,integral_add (integrable_support μ s hs int p) (int v),
    projection_zero μ neg v,add_zero]

variable (norm : ∀ v : E, c * (∫ z, |⟪z,v⟫_ℝ| ∂μ) = 2 * ‖v‖)

include hc int neg norm

theorem meanWidth_le_sum (p : ι → E) :
    meanWidth μ c s hs p ≤ ∑ i ∈ s, ‖p i‖ := by
  let pos := fun (i : ι) (z : E) => (1/2 : ℝ) * (⟪z,p i⟫_ℝ + |⟪z,p i⟫_ℝ|)
  have ip (i : ι) : Integrable (pos i) μ :=
    ((int (p i)).add (int (p i)).abs).const_mul _
  have point (z : E) : support p s hs z ≤ ∑ i ∈ s, pos i z := by
    refine sup'_le _ _ (fun i hi => ?_)
    have nn (j : ι) (_ : j ∈ s) : 0 ≤ pos j z := by
      unfold pos
      linarith only [neg_le_abs ⟪z,p j⟫_ℝ]
    refine le_trans ?_ (single_le_sum nn hi)
    unfold pos
    linarith only [le_abs_self ⟪z,p i⟫_ℝ]
  have bound := integral_mono (integrable_support μ s hs int p)
    (integrable_finset_sum s (fun i _ => ip i)) point
  rw [integral_finset_sum _ (fun i _ => ip i)] at bound
  refine (mul_le_mul_of_nonneg_left bound hc).trans_eq ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold pos
  rw [integral_const_mul,integral_add (int (p i)) (int (p i)).abs,
    projection_zero μ neg (p i),zero_add]
  linarith only [norm (p i)]

theorem meanWidth_transport (p q : ι → E) :
    |meanWidth μ c s hs p - meanWidth μ c s hs q| ≤ ∑ i ∈ s, dist (p i) (q i) := by
  have bound (u v : ι → E) :
      meanWidth μ c s hs u - meanWidth μ c s hs v ≤ ∑ i ∈ s, dist (u i) (v i) := by
    have le := meanWidth_add_le μ c s hs hc int (u-v) v
    rw [sub_add_cancel] at le
    simp only [dist_eq_norm]
    exact (sub_le_iff_le_add.mpr le).trans (meanWidth_le_sum μ c s hs hc int neg norm (u-v))
  rw [abs_sub_le_iff]
  exact ⟨bound p q,by simpa only [dist_comm] using bound q p⟩

#print axioms meanWidth_convex
#print axioms meanWidth_translate
#print axioms meanWidth_transport
end ATG.Geo
