import GeoIsometry
import GeoGeometry

/-! A finite placement in an arbitrary real inner product space has a
finite-dimensional span. Congruence makes the resulting width independent
of the realization. No Gaussian measure on the ambient space is needed. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset MeasureTheory

variable {ι I E F : Type} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def lifted (p : ι → E) (i : ι) : Submodule.span ℝ (Set.range p) :=
  ⟨p i,Submodule.subset_span (Set.mem_range_self i)⟩

def hilbertWidth (s : Finset ι) (hs : s.Nonempty) (p : ι → E) : ℝ := by
  let V := Submodule.span ℝ (Set.range p)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range p)
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  exact gaussianWidth (E := V) s hs (lifted p)

theorem hilbert_realization [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (s : Finset ι) (hs : s.Nonempty) (p : ι → E) (q : ι → F)
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    hilbertWidth s hs p = gaussianWidth s hs q := by
  let V := Submodule.span ℝ (Set.range p)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range p)
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  exact meanWidth_congr (E := V) s hs (lifted p) q h

theorem hilbert_congr (s : Finset ι) (hs : s.Nonempty) (p : ι → E) (q : ι → F)
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    hilbertWidth s hs p = hilbertWidth s hs q := by
  let V := Submodule.span ℝ (Set.range q)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range q)
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  exact hilbert_realization (F := V) s hs p (lifted q) h

theorem hilbert_cuts [DecidableEq ι] (p : ι → E) :
    ∃ P : Cuts ι, (∀ (s : Finset ι) (hs : s.Nonempty), width P.w s = hilbertWidth s hs p) ∧
      ∀ i j, width P.w {i,j} = dist (p i) (p j) := by
  let V := Submodule.span ℝ (Set.range p)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range p)
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  exact gaussian_cuts (E := V) (lifted p)

#print axioms hilbert_congr
#print axioms hilbert_cuts
end ATG.Geo
