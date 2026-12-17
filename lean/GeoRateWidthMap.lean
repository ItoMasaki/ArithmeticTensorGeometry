import GeoHilbert

/-! Mapping a support into a larger placement preserves its width when
the labeled distances agree. The extra sites can enlarge the ambient
span, so evaluate both Gaussian maxima in that same finite span. -/
noncomputable section
namespace ATG.Geo
open Finset

variable {ι κ E F : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem hilbertWidth_map (s : Finset ι) (hs : s.Nonempty) (p : ι → E) (q : κ → F)
    (e : ι ↪ κ) (hd : ∀ i j, dist (p i) (p j) = dist (q (e i)) (q (e j))) :
    hilbertWidth s hs p = hilbertWidth (s.map e) hs.map q := by
  let V := Submodule.span ℝ (Set.range q)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range q)
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  let u (i : κ) : V := ⟨q i,Submodule.subset_span (Set.mem_range_self i)⟩
  rw [hilbert_realization s hs p (u ∘ e) hd,
    hilbert_realization (s.map e) hs.map q u (fun _ _ => rfl)]
  unfold gaussianWidth meanWidth support
  simp only [sup'_map,Function.comp_def]

#print axioms hilbertWidth_map
end ATG.Geo
