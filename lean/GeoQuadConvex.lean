import GeoHilbert

/-! For a four-cycle with intersecting diagonals, every real projection
traverses its range exactly twice. Averaging gives the perimeter formula
even for a degenerate cycle in an infinite-dimensional ambient space. -/
noncomputable section
namespace ATG.Geo
open Finset MeasureTheory
open scoped InnerProductSpace

private theorem diagonal_interval (a b t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (1 - t) * a + t * b ∈ Set.Icc (min a b) (max a b) := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (min_le_right a b) ht.1]
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (le_max_right a b) ht.1]

/-- Sorting the endpoints within either diagonal preserves the perimeter. -/
private theorem sort_diagonals (a b c d : ℝ) :
    |a - b| + |b - c| + |c - d| + |d - a| =
      |min b d - min a c| + |max a c - min b d| +
      |max b d - max a c| + |max b d - min a c| := by
  rcases le_total a c with h|h <;>
    [rw [min_eq_left h, max_eq_right h]; rw [min_eq_right h, max_eq_left h]]
  all_goals
    rcases le_total b d with k|k <;>
      [rw [min_eq_left k, max_eq_right k]; rw [min_eq_right k, max_eq_left k]]
  all_goals simp only [abs_sub_comm] <;> ring

private theorem line_cycle (x : Fin 4 → ℝ)
    (left : min (x 0) (x 2) ≤ max (x 1) (x 3))
    (right : min (x 1) (x 3) ≤ max (x 0) (x 2)) :
    2 * (univ.sup' univ_nonempty x - univ.inf' univ_nonempty x) =
      |x 0 - x 1| + |x 1 - x 2| + |x 2 - x 3| + |x 3 - x 0| := by
  have sites : (univ : Finset (Fin 4)) = {0, 2} ∪ {1, 3} := by decide
  have ac : ({0, 2} : Finset (Fin 4)).Nonempty := by simp
  have bd : ({1, 3} : Finset (Fin 4)).Nonempty := by simp
  simp only [sites, sup'_union ac bd, inf'_union ac bd,
    sup'_insert (singleton_nonempty _), inf'_insert (singleton_nonempty _),
    sup'_singleton, inf'_singleton]
  rw [sort_diagonals, abs_of_nonneg (sub_nonneg.mpr left),
    abs_of_nonneg (sub_nonneg.mpr right), ← max_sub_min_eq_abs, ← max_sub_min_eq_abs]
  linarith only [max_add_min (min (x 0) (x 2)) (min (x 1) (x 3)),
    max_add_min (max (x 0) (x 2)) (max (x 1) (x 3))]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem gaussian_cycle [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : Fin 4 → E) (t u : ℝ) (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1)
    (meet : (1 - t) • p 0 + t • p 2 = (1 - u) • p 1 + u • p 3) :
    2 * gaussianWidth univ univ_nonempty p =
      dist (p 0) (p 1) + dist (p 1) (p 2) + dist (p 2) (p 3) + dist (p 3) (p 0) := by
  let x := fun (z : E) i => ⟪z, p i⟫_ℝ
  have projection (z : E) :
      2 * (univ.sup' univ_nonempty (x z) - univ.inf' univ_nonempty (x z)) =
        |⟪z, p 0 - p 1⟫_ℝ| + |⟪z, p 1 - p 2⟫_ℝ| + |⟪z, p 2 - p 3⟫_ℝ| +
        |⟪z, p 3 - p 0⟫_ℝ| := by
    have e := congrArg (fun v => ⟪z, v⟫_ℝ) meet
    simp only [inner_add_right, real_inner_smul_right] at e
    have h := diagonal_interval (x z 0) (x z 2) t ht
    have k := diagonal_interval (x z 1) (x z 3) u hu
    simp only [inner_sub_right]
    exact line_cycle (x z) (h.1.trans (e.le.trans k.2)) (k.1.trans (e.ge.trans h.2))
  let e := (LinearIsometryEquiv.neg ℝ (E := E)).toMeasurableEquiv
  have symm (z i) : x (e z) i = -x z i := inner_neg_left _ _
  have range := integral_range (normalLaw E) x (fun i => normal_integrable (p i))
    e normal_neg symm univ univ_nonempty
  have edge (i j : Fin 4) := (normal_integrable (p i - p j)).abs
  have eq := integral_congr_ae (μ := normalLaw E) (Filter.Eventually.of_forall projection)
  rw [integral_const_mul, range,
    integral_add (((edge 0 1).add'' (edge 1 2)).add'' (edge 2 3)) (edge 3 0),
    integral_add ((edge 0 1).add'' (edge 1 2)) (edge 2 3),
    integral_add (edge 0 1) (edge 1 2)] at eq
  have scaled := congrArg ((Real.sqrt (2 * Real.pi)) * ·) eq
  simp only [mul_add, normal_moment] at scaled
  simp only [gaussianWidth, meanWidth, support, dist_eq_norm]
  unfold x at scaled
  linarith only [scaled]

/-- When the diagonal segments intersect, twice the Hilbert width
equals the perimeter in cycle order. Repeated vertices are allowed. -/
theorem hilbert_cycle (p : Fin 4 → E)
    (crossing : ∃ t u : ℝ, t ∈ Set.Icc 0 1 ∧ u ∈ Set.Icc 0 1 ∧
      (1 - t) • p 0 + t • p 2 = (1 - u) • p 1 + u • p 3) :
    2 * hilbertWidth univ univ_nonempty p =
      dist (p 0) (p 1) + dist (p 1) (p 2) + dist (p 2) (p 3) + dist (p 3) (p 0) := by
  obtain ⟨t, u, ht, hu, meet⟩ := crossing
  let V := Submodule.span ℝ (Set.range p)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range p)
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  let q (i : Fin 4) : V := ⟨p i, Submodule.subset_span (Set.mem_range_self i)⟩
  rw [hilbert_realization (F := V) univ univ_nonempty p q (fun _ _ => rfl)]
  exact gaussian_cycle q t u ht hu (Subtype.ext meet)

#print axioms hilbert_cycle
end ATG.Geo
