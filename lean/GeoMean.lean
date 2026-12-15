import GeoIntegrate

/-! Under reflection symmetry, the expected range is twice the expected
maximum. This gives the same cut representation in the normalization
used for mean width. -/
noncomputable section
namespace ATG.Geo
open Finset MeasureTheory
open scoped Classical

variable {ι Ω : Type} [DecidableEq ι]

theorem range_pair (i j : ι) (v : ι → ℝ) :
    ({i,j} : Finset ι).sup' (by simp) v - ({i,j} : Finset ι).inf' (by simp) v =
      |v i - v j| := by
  rw [sup'_insert (singleton_nonempty j),inf'_insert (singleton_nonempty j),
    sup'_singleton,inf'_singleton]
  exact (max_sub_min_eq_abs _ _).trans (abs_sub_comm _ _)

variable [MeasurableSpace Ω] (μ : Measure Ω) (x : Ω → ι → ℝ)
    (hx : ∀ i, Integrable (fun z => x z i) μ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ)
    (symm : ∀ z i, x (e z) i = -x z i)

include hx he symm

omit [DecidableEq ι] in
theorem integral_range (s : Finset ι) (hs : s.Nonempty) :
    (∫ z, (s.sup' hs (x z) - s.inf' hs (x z)) ∂μ) =
      2 * ∫ z, s.sup' hs (x z) ∂μ := by
  have flip (z : Ω) : s.sup' hs (x (e z)) = -s.inf' hs (x z) := by
    apply le_antisymm
    · apply sup'_le
      intro i hi
      rw [symm]
      exact neg_le_neg (inf'_le _ hi)
    · rw [neg_le]
      apply le_inf'
      intro i hi
      rw [neg_le,← symm]
      exact le_sup' _ hi
  have eq := he.integral_comp' (fun z => s.sup' hs (x z))
  simp only [flip,integral_neg] at eq
  rw [integral_sub (integrable_sup μ x hx s hs) (integrable_inf μ x hx s hs)]
  linarith only [eq]

variable [Fintype ι]

theorem mean_weights (C : ℝ) (hC : 0 ≤ C) :
    ∃ w : Finset ι → ℝ, (∀ L, 0 ≤ w L) ∧ (∀ L, ¬ Cross L univ → w L = 0) ∧
      ∀ (s : Finset ι) (hs : s.Nonempty),
        (∑ L : Finset ι, if Cross L s then w L else 0) = C * ∫ z, s.sup' hs (x z) ∂μ := by
  obtain ⟨w,nn,off,cover⟩ := integral_weights μ x hx (C/2) (by positivity)
  refine ⟨w,nn,off,fun s hs => ?_⟩
  rw [cover s hs,integral_range μ x hx e he symm s hs]
  ring

#print axioms range_pair
#print axioms mean_weights
end ATG.Geo
