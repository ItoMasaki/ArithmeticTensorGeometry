import GeoHilbert

/-! Two placements and all of their linear combinations fit in one
finite-dimensional subspace. This gives simultaneous convexity and
transport in the ambient real inner product space. -/
noncomputable section
namespace ATG.Geo
open Finset

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem common_span (s : Finset ι) (hs : s.Nonempty) (p q : ι → E) :
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      hilbertWidth s hs (a • p + b • q) ≤ a • hilbertWidth s hs p + b • hilbertWidth s hs q) ∧
    (∀ a : ℝ, 0 ≤ a → hilbertWidth s hs (a • p) = a * hilbertWidth s hs p) ∧
    |hilbertWidth s hs p - hilbertWidth s hs q| ≤ ∑ i ∈ s, dist (p i) (q i) := by
  let V := Submodule.span ℝ (Set.range p ∪ Set.range q)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ
    ((Set.finite_range p).union (Set.finite_range q))
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  let u : ι → V := fun i => ⟨p i,Submodule.subset_span (Or.inl (Set.mem_range_self i))⟩
  let v : ι → V := fun i => ⟨q i,Submodule.subset_span (Or.inr (Set.mem_range_self i))⟩
  obtain ⟨conv,_,scale,bound⟩ := gaussian_geometry (E := V) s hs
  rw [hilbert_realization s hs p u (fun _ _ => rfl),
      hilbert_realization s hs q v (fun _ _ => rfl)]
  refine ⟨fun a b ha hb hab => ?_,fun a ha => ?_,bound u v⟩
  · rw [hilbert_realization s hs (a • p + b • q) (a • u + b • v) (fun _ _ => rfl)]
    exact conv.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  · rw [hilbert_realization s hs (a • p) (a • u) (fun _ _ => rfl)]
    exact scale u a ha

theorem hilbert_geometry (s : Finset ι) (hs : s.Nonempty) :
    ConvexOn ℝ Set.univ (hilbertWidth (E := E) s hs) ∧
    (∀ (p : ι → E) (v : E), hilbertWidth s hs (fun i => p i + v) = hilbertWidth s hs p) ∧
    (∀ (p : ι → E) (a : ℝ), 0 ≤ a → hilbertWidth s hs (a • p) = a * hilbertWidth s hs p) ∧
    (∀ (p q : ι → E), |hilbertWidth s hs p - hilbertWidth s hs q| ≤
      ∑ i ∈ s, dist (p i) (q i)) := by
  refine ⟨⟨convex_univ,?_⟩,fun p v => ?_,fun p => (common_span s hs p p).2.1,
    fun p q => (common_span s hs p q).2.2⟩
  · intro p _ q _ a b
    exact (common_span s hs p q).1 a b
  · exact hilbert_congr s hs _ _ (fun i j => dist_add_right (p i) (p j) v)

#print axioms hilbert_geometry
end ATG.Geo
