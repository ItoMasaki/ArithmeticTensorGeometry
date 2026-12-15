import GeoLine
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An integrable family of real projections gives one nonnegative
measure on cuts, simultaneously representing every projected range. -/
noncomputable section
namespace ATG.Geo
open Finset MeasureTheory
open scoped Classical

variable {ι Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Ω → ι → ℝ)
    (hx : ∀ i, Integrable (fun z => x z i) μ)

include hx

theorem integrable_sup (s : Finset ι) (hs : s.Nonempty) :
    Integrable (fun z => s.sup' hs (x z)) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hx i
  | cons i s hi hs ih =>
    simp only [sup'_cons hs]
    exact (hx i).sup ih

theorem integrable_inf (s : Finset ι) (hs : s.Nonempty) :
    Integrable (fun z => s.inf' hs (x z)) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hx i
  | cons i s hi hs ih =>
    simp only [inf'_cons hs]
    exact (hx i).inf ih

variable [Fintype ι] [DecidableEq ι]

theorem integrable_gap (L : Finset ι) :
    Integrable (fun z => gap (x z) L) μ := by
  by_cases h : L.Nonempty ∧ Lᶜ.Nonempty
  · simp only [gap,dif_pos h]
    exact (integrable_zero Ω ℝ μ).sup
      ((integrable_inf μ x hx _ h.2).sub (integrable_sup μ x hx _ h.1))
  · simp only [gap,dif_neg h]
    exact integrable_zero Ω ℝ μ

theorem integral_weights (c : ℝ) (hc : 0 ≤ c) :
    ∃ w : Finset ι → ℝ, (∀ L, 0 ≤ w L) ∧ (∀ L, ¬ Cross L univ → w L = 0) ∧
      ∀ (s : Finset ι) (hs : s.Nonempty),
        (∑ L : Finset ι, if Cross L s then w L else 0) =
          c * ∫ z, (s.sup' hs (x z) - s.inf' hs (x z)) ∂μ := by
  refine ⟨fun L => c * ∫ z, gap (x z) L ∂μ,fun L => mul_nonneg hc
    (integral_nonneg fun z => gap_nonneg (x z) L),?_,?_⟩
  · intro L h
    simp [fun z => gap_zero (x z) L h]
  · intro s hs
    rw [← sum_filter, ← mul_sum, ← integral_finset_sum _
      (fun L _ => integrable_gap μ x hx L)]
    simp only [sum_filter,sum_gap _ s hs]

#print axioms integral_weights
end ATG.Geo
