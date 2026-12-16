import GeoDualPrice

/-! Interpolation between two corrections is a one-variable convex
optimization problem. The tangent bound gives exact certificates for
both endpoints and for interior choices without computing a derivative. -/
noncomputable section
namespace ATG.Geo
open Finset Real

variable {I : Type} [Fintype I]

/-- Mass at the interpolation parameter `z`, from `F` to `D`. -/
def interpolatedMass (δ : ℝ) (W D F : I → ℝ) (z : ℝ) : ℝ :=
  dualMass δ W (fun i => z * D i + (1 - z) * F i)

theorem interpolatedMass_convex (δ : ℝ) (W D F : I → ℝ) :
    ConvexOn ℝ Set.univ (interpolatedMass δ W D F) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith only [hb, hab]⟩
  have eq : b = 1 - a := by linarith only [hab]
  subst b
  let G (z : ℝ) (i : I) := z * D i + (1 - z) * F i
  have affine : G (a * x + (1 - a) * y) = fun i => a * G x i + (1 - a) * G y i := by
    funext i
    unfold G
    ring
  change dualMass δ W (G (a * x + (1 - a) * y)) ≤ _
  rw [affine]
  exact dualMass_convex δ W (G x) (G y) a ha'

theorem interpolatedMass_min (δ : ℝ) (W D F : I → ℝ) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      interpolatedMass δ W D F z ≤ interpolatedMass δ W D F y := by
  have cont : Continuous (interpolatedMass δ W D F) := by
    unfold interpolatedMass dualMass
    simp only [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact continuous_finset_sum _ fun i _ => continuous_exp.comp (by fun_prop)
  obtain ⟨z, hz, least⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    cont.continuousOn
  exact ⟨z, hz, fun _ hy => least hy⟩

/-- A global lower bound by the tangent line at any real parameter. -/
theorem interpolatedMass_tangent (δ : ℝ) (W D F : I → ℝ) (z y : ℝ) :
    interpolatedMass δ W D F z + log 2 / δ * ((y - z) *
      ∑ i, (D i - F i) * (2 : ℝ) ^ ((W i + (z * D i + (1 - z) * F i)) / δ)) ≤
      interpolatedMass δ W D F y := by
  unfold interpolatedMass dualMass
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  let base := log 2 * ((W i + (z * D i + (1 - z) * F i)) / δ)
  let shift := log 2 / δ * ((y - z) * (D i - F i))
  calc
    _ = (shift + 1) * exp base := by unfold shift base; ring
    _ ≤ exp shift * exp base := mul_le_mul_of_nonneg_right (add_one_le_exp shift) (exp_pos _).le
    _ = _ := by
      rw [← exp_add]
      congr 1
      unfold shift base
      ring

private theorem interpolatedMass_of_sign {δ : ℝ} (h : 0 < δ) (W D F : I → ℝ) (z y : ℝ)
    (sign : 0 ≤ (y - z) * ∑ i, (D i - F i) *
      (2 : ℝ) ^ ((W i + (z * D i + (1 - z) * F i)) / δ)) :
    interpolatedMass δ W D F z ≤ interpolatedMass δ W D F y := by
  have scale : 0 ≤ log 2 / δ := div_nonneg (log_pos (by norm_num : (1 : ℝ) < 2)).le h.le
  exact (le_add_of_nonneg_right (mul_nonneg scale sign)).trans (interpolatedMass_tangent δ W D F z y)

/-- A vanishing signed sum certifies global optimality. -/
theorem interpolatedMass_optimal {δ : ℝ} (h : 0 < δ) (W D F : I → ℝ) (z : ℝ)
    (stationary : ∑ i, (D i - F i) * (2 : ℝ) ^ ((W i + (z * D i + (1 - z) * F i)) / δ) = 0)
    (y : ℝ) : interpolatedMass δ W D F z ≤ interpolatedMass δ W D F y := by
  apply interpolatedMass_of_sign h
  rw [stationary, mul_zero]

theorem interpolatedMass_left {δ : ℝ} (h : 0 < δ) (W D F : I → ℝ)
    (slope : 0 ≤ ∑ i, (D i - F i) * (2 : ℝ) ^ ((W i + F i) / δ))
    (y : ℝ) (hy : 0 ≤ y) : interpolatedMass δ W D F 0 ≤ interpolatedMass δ W D F y := by
  apply interpolatedMass_of_sign h
  simp only [sub_zero, zero_mul, one_mul, zero_add]
  exact mul_nonneg hy slope

theorem interpolatedMass_right {δ : ℝ} (h : 0 < δ) (W D F : I → ℝ)
    (slope : ∑ i, (D i - F i) * (2 : ℝ) ^ ((W i + D i) / δ) ≤ 0)
    (y : ℝ) (hy : y ≤ 1) : interpolatedMass δ W D F 1 ≤ interpolatedMass δ W D F y := by
  apply interpolatedMass_of_sign h
  simp only [sub_self, zero_mul, one_mul, add_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy) slope

/-- A permutation preserving the prices and exchanging the two
corrections certifies an optimal split at the midpoint. -/
theorem interpolatedMass_midpoint (δ : ℝ) (W D F : I → ℝ) (e : Equiv.Perm I)
    (w : ∀ i, W (e i) = W i) (d : ∀ i, D (e i) = F i) (f : ∀ i, F (e i) = D i)
    (y : ℝ) : interpolatedMass δ W D F (1 / 2) ≤ interpolatedMass δ W D F y := by
  have symm : interpolatedMass δ W D F y = interpolatedMass δ W D F (1 - y) := by
    unfold interpolatedMass dualMass
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    simp only [w, d, f, sub_sub_cancel, add_comm (y * F i)]
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have avg := (interpolatedMass_convex δ W D F).2 (Set.mem_univ y) (Set.mem_univ (1 - y))
    half half (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * y + 1 / 2 * (1 - y) = 1 / 2 by ring, ← symm] at avg
  linarith only [avg]

/-- The endpoint signs in a bisection bracket certify that it contains
a minimizer and that its better endpoint improves or preserves the best
value at the original endpoints. -/
theorem interpolatedMass_bracket {δ : ℝ} (h : 0 < δ) (W D F : I → ℝ) (l u : ℝ)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    (lower : ∑ i, (D i - F i) * (2 : ℝ) ^ ((W i + (l * D i + (1 - l) * F i)) / δ) ≤ 0)
    (upper : 0 ≤ ∑ i, (D i - F i) * (2 : ℝ) ^ ((W i + (u * D i + (1 - u) * F i)) / δ)) :
    (∃ z ∈ Set.Icc l u, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      interpolatedMass δ W D F z ≤ interpolatedMass δ W D F y) ∧
    min (interpolatedMass δ W D F l) (interpolatedMass δ W D F u) ≤
      min (interpolatedMass δ W D F 0) (interpolatedMass δ W D F 1) := by
  have left (y : ℝ) (hy : y ≤ l) : interpolatedMass δ W D F l ≤ interpolatedMass δ W D F y :=
    interpolatedMass_of_sign h W D F l y
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy) lower)
  have right (y : ℝ) (hy : u ≤ y) : interpolatedMass δ W D F u ≤ interpolatedMass δ W D F y :=
    interpolatedMass_of_sign h W D F u y (mul_nonneg (sub_nonneg.mpr hy) upper)
  refine ⟨?_, min_le_min (left 0 hl) (right 1 hu)⟩
  obtain ⟨z, _, least⟩ := interpolatedMass_min δ W D F
  rcases le_total z l with hzl|hlz
  · exact ⟨l, ⟨le_rfl, hlu⟩, fun y hy => (left z hzl).trans (least y hy)⟩
  rcases le_total u z with huz|hzu
  · exact ⟨u, ⟨hlu, le_rfl⟩, fun y hy => (right z huz).trans (least y hy)⟩
  exact ⟨z, ⟨hlz, hzu⟩, least⟩

#print axioms interpolatedMass_convex
#print axioms interpolatedMass_min
#print axioms interpolatedMass_tangent
#print axioms interpolatedMass_optimal
#print axioms interpolatedMass_left
#print axioms interpolatedMass_right
#print axioms interpolatedMass_midpoint
#print axioms interpolatedMass_bracket
end ATG.Geo
