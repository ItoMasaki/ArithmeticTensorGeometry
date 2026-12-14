import Directional
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Boundary flux for a centered measure of directions, including a continuum.
The choice of incoming ports only needs to maximize projection almost everywhere.
-/
noncomputable section
namespace ATG.Boundary.Lattice
open Finset MeasureTheory

variable {D : Type} [MeasurableSpace D] {μ : Measure D}

/-- A support function over a finite set is integrable whenever the
individual projections are. -/
theorem integrable_max {J : Type} {s : Finset J} (hs : s.Nonempty)
    (f : J → D → ℝ) (h : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun d => s.sup' hs (fun i => f i d)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    by_cases hn : s.Nonempty
    · simp only [sup'_insert hn]
      exact (h i (mem_insert_self i s)).sup (ih hn (fun j hj => h j (mem_insert_of_mem hj)))
    · have hz := not_nonempty_iff_eq_empty.mp hn
      subst s
      simpa using h i (by simp)

variable {Λ I : Type} [AddCommGroup Λ] [DecidableEq Λ] [Fintype I] [DecidableEq I]
  [Nonempty I] (T : Finset Λ) (step : I → Λ) (dir : D → Λ →+ ℝ) (pick : D → I)

/-- Measure version of the centered boundary identity. The integral is
genuine even if the chosen maximizer is not itself measurable. -/
theorem measure_flux (proj : ∀ x, Integrable (fun d => dir d x) μ)
    (top : ∀ᵐ d ∂μ, ∀ i, dir d (step i) ≤ dir d (step (pick d)))
    (center : ∀ x, ∫ d, dir d x ∂μ = 0) :
    Integrable (fun d => ∑ p : Input T step (pick d), dir d p.val.1.val) μ ∧
    (∫ d, ∑ p : Input T step (pick d), dir d p.val.1.val ∂μ) =
      T.card * ∫ d, univ.sup' univ_nonempty (fun i => dir d (step i)) ∂μ := by
  let m := fun d => univ.sup' univ_nonempty (fun i => dir d (step i))
  have hm : Integrable m μ :=
    integrable_max univ_nonempty (fun i d => dir d (step i)) (fun i _ => proj _)
  have sums {S : Type} [Fintype S] (x : S → Λ) :
      Integrable (fun d => ∑ s, dir d (x s)) μ ∧ (∫ d, ∑ s, dir d (x s) ∂μ) = 0 := by
    have hi (s : S) (_ : s ∈ univ) : Integrable (fun d => dir d (x s)) μ := proj _
    exact ⟨integrable_finset_sum univ hi, (integral_finset_sum univ hi).trans (by simp [center])⟩
  obtain ⟨hc,zc⟩ := sums (fun v : Check T step => v.val)
  obtain ⟨ho,zo⟩ := sums (fun o : ↥T => o.val)
  obtain ⟨hi,zi⟩ := sums step
  have eq : (fun d => ∑ p : Input T step (pick d), dir d p.val.1.val) =ᵐ[μ]
      (fun d => ((Fintype.card I : ℝ)-1) *
        ((∑ v : Check T step, dir d v.val) - ∑ o : ↥T, dir d o.val) +
        T.card * (m d - ∑ i, dir d (step i))) := by
    filter_upwards [top] with d hd
    have mx : dir d (step (pick d)) = m d :=
      le_antisymm (le_sup' (fun i => dir d (step i)) (mem_univ (pick d)))
        (sup'_le _ _ (fun i _ => hd i))
    rw [directional, mx]
  have hl := (hc.sub ho).const_mul ((Fintype.card I : ℝ)-1)
  have hr := (hm.sub hi).const_mul (T.card : ℝ)
  simp only [Pi.sub_apply] at hl hr
  refine ⟨(hl.add hr).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_add hl hr, integral_const_mul, integral_const_mul,
    integral_sub hc ho, integral_sub hm hi, zc, zo, zi]
  simp [m]

#print axioms measure_flux

/-- Parallel copies of independent labels. For t copies with positions
rescaled by 1/R, use factor = t/R and bits = log₂ of each alphabet size.
The right-hand side is the total support width in the supplied measure. -/
theorem labels_flux {L : Type} [Fintype L] {J : L → Type}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (J i)]
    (steps : ∀ i, J i → Λ) (picks : ∀ i, D → J i) (factor : ℝ) (bits : L → ℝ)
    (proj : ∀ x, Integrable (fun d => dir d x) μ)
    (top : ∀ i, ∀ᵐ d ∂μ, ∀ j, dir d (steps i j) ≤ dir d (steps i (picks i d)))
    (center : ∀ x, ∫ d, dir d x ∂μ = 0) :
    (∫ d, factor * ∑ i, bits i * ∑ p : Input T (steps i) (picks i d), dir d p.val.1.val ∂μ) =
      (factor * T.card) * ∑ i, bits i *
        ∫ d, univ.sup' univ_nonempty (fun j => dir d (steps i j)) ∂μ := by
  have h (i : L) := measure_flux T (steps i) dir (picks i) proj (top i) center
  rw [integral_const_mul, integral_finset_sum univ (fun i _ => (h i).1.const_mul (bits i))]
  simp_rw [integral_const_mul, fun i => (h i).2, mul_left_comm (bits _) (T.card : ℝ), ← mul_sum]
  ring

#print axioms labels_flux
end ATG.Boundary.Lattice
