import GeoGaussVertex
import GeoGaussEdges
import GeoGeometry

/-! The four vertex cones partition projection space up to null ties.
Pairing the moments on adjacent cones yields a formula in six distances. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory Finset
open scoped InnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def winner (a b c d : E) := (vertexCone a b c d).indicator (fun z => ⟪z,a⟫_ℝ)

private theorem split_support (p : Fin 4 → E) (z : E)
    (h : Function.Injective (fun i => ⟪z,p i⟫_ℝ)) :
    support p univ univ_nonempty z =
      winner (p 0) (p 1) (p 2) (p 3) z + winner (p 1) (p 0) (p 2) (p 3) z +
      winner (p 2) (p 0) (p 1) (p 3) z + winner (p 3) (p 0) (p 1) (p 2) z := by
  obtain ⟨m,_,eq⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset (Fin 4)).Nonempty)
    (fun i => ⟪z,p i⟫_ℝ)
  have gt (i : Fin 4) (ne : i ≠ m) : ⟪z,p i⟫_ℝ < ⟪z,p m⟫_ℝ :=
    lt_of_le_of_ne ((le_sup' (fun j => ⟪z,p j⟫_ℝ) (mem_univ i)).trans_eq eq) (h.ne ne)
  rw [support,eq]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  · have a := gt 1 (by decide)
    have b := gt 2 (by decide)
    have c := gt 3 (by decide)
    simp [winner,Set.indicator,vertexCone,inner_sub_right,a,b,c,not_lt.mpr a.le,not_lt.mpr b.le,not_lt.mpr c.le]
  · have a := gt 0 (by decide)
    have b := gt 2 (by decide)
    have c := gt 3 (by decide)
    simp [winner,Set.indicator,vertexCone,inner_sub_right,a,b,c,not_lt.mpr a.le,not_lt.mpr b.le,not_lt.mpr c.le]
  · have a := gt 0 (by decide)
    have b := gt 1 (by decide)
    have c := gt 3 (by decide)
    simp [winner,Set.indicator,vertexCone,inner_sub_right,a,b,c,not_lt.mpr a.le,not_lt.mpr b.le,not_lt.mpr c.le]
  · have a := gt 0 (by decide)
    have b := gt 1 (by decide)
    have c := gt 2 (by decide)
    simp [winner,Set.indicator,vertexCone,inner_sub_right,a,b,c,not_lt.mpr a.le,not_lt.mpr b.le,not_lt.mpr c.le]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem no_ties (p : Fin 4 → E) (h : Function.Injective p) :
    ∀ᵐ z ∂normalLaw E, Function.Injective (fun i => ⟪z,p i⟫_ℝ) := by
  have pair (i j : Fin 4) : ∀ᵐ z ∂normalLaw E, ⟪z,p i⟫_ℝ = ⟪z,p j⟫_ℝ → i = j := by
    by_cases eq : i = j
    · exact Filter.Eventually.of_forall fun _ _ => eq
    filter_upwards [normal_ae_ne_zero (sub_ne_zero.mpr (h.ne eq))] with z hz e
    exact (hz (by rw [inner_sub_right,e,sub_self])).elim
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (pair i))] with z hz i j
  exact hz i j

theorem gaussian_width_edges (p : Fin 4 → E)
    (h : strictTriples (fun i j => dist (p i) (p j))) :
    gaussianWidth univ univ_nonempty p = edgeWidth (fun i j => dist (p i) (p j)) := by
  obtain ⟨a,b,c,d⟩ := (strictTriples_iff p).mp h
  have inj : Function.Injective p := by
    intro i j e
    by_contra ne
    obtain ⟨k,ik,jk⟩ : ∃ k : Fin 4, i ≠ k ∧ j ≠ k := by
      exact (by decide : ∀ i j : Fin 4, ∃ k : Fin 4, i ≠ k ∧ j ≠ k) i j
    have ht := h i k j ik ne jk.symm
    simp [e] at ht
  have int (x y v w : E) : Integrable (winner x y v w) (normalLaw E) :=
    (normal_integrable _).indicator (vertexCone_measurable ..)
  have eq := integral_congr_ae ((no_ties p inj).mono fun z hz => split_support p z hz)
  rw [gaussianWidth,meanWidth,eq,
    integral_add (((int ..).add'' (int ..)).add'' (int ..)) (int ..),
    integral_add ((int ..).add'' (int ..)) (int ..),integral_add (int ..) (int ..),
    ← vertex_sum_eq_edges p]
  simp only [winner,integral_indicator (vertexCone_measurable ..),mul_add,
    vertex_moment a,vertex_moment b,vertex_moment c,vertex_moment d]

#print axioms gaussian_width_edges
end ATG.Geo
