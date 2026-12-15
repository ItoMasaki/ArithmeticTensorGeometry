import GeoNormal
import GeoConvex

/-! The Gaussian width is realized simultaneously by one monotone
evaluation of all label products and by its full selector increments.
No direct-sum law for arbitrary supports is asserted here. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset MeasureTheory

variable {ι I E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

abbrev gaussianWidth (s : Finset ι) (hs : s.Nonempty) :=
  meanWidth (normalLaw E) (Real.sqrt (2*Real.pi)) s hs

theorem gaussian_cuts (p : ι → E) :
    ∃ P : Cuts ι, (∀ (s : Finset ι) (hs : s.Nonempty), width P.w s = gaussianWidth s hs p) ∧
      ∀ i j, width P.w {i,j} = dist (p i) (p j) :=
  projections (normalLaw E) _ (by positivity) normal_integrable normal_moment normal_neg p

theorem gaussian_pair (p : ι → E) (i j : ι) :
    gaussianWidth {i,j} (by simp) p = dist (p i) (p j) := by
  obtain ⟨P,w,e⟩ := gaussian_cuts p
  rw [← w,e]

theorem gaussian_triangle (p : ι → E) (i j k : ι) :
    2 * gaussianWidth {i,j,k} (by simp) p =
      dist (p i) (p j) + dist (p j) (p k) + dist (p k) (p i) := by
  obtain ⟨P,w,e⟩ := gaussian_cuts p
  rw [← w,width_triple,e,e,e]

omit [Fintype ι] [DecidableEq ι] in
theorem gaussian_geometry (s : Finset ι) (hs : s.Nonempty) :
    ConvexOn ℝ Set.univ (gaussianWidth (E := E) s hs) ∧
    (∀ (p : ι → E) (v : E), gaussianWidth s hs (fun i => p i + v) = gaussianWidth s hs p) ∧
    (∀ (p : ι → E) (a : ℝ), 0 ≤ a → gaussianWidth s hs (a • p) = a * gaussianWidth s hs p) ∧
    (∀ (p q : ι → E), |gaussianWidth s hs p - gaussianWidth s hs q| ≤
      ∑ i ∈ s, dist (p i) (q i)) :=
  ⟨meanWidth_convex _ _ _ _ (by positivity) normal_integrable,
   meanWidth_translate _ _ _ _ normal_integrable normal_neg,
   meanWidth_smul _ _ _ _,
   meanWidth_transport _ _ _ _ (by positivity) normal_integrable normal_neg normal_moment⟩

variable [Nonempty ι] [Fintype I] [DecidableEq I] [Nonempty I]

theorem gaussian_labels (p : ι → E) :
    ∃ H : Based ι → ℝ, Monotone H ∧
      (∀ (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty) (t : I → ℕ),
       H (target S t) = ∑ i, t i * gaussianWidth (S i) (hs i) p) ∧
      ∀ (S : I → Finset ι) (x : I → ℕ) (k : ℕ),
       H (supply S x k) = H (supply S x 0) + k * gaussianWidth univ univ_nonempty p := by
  obtain ⟨P,w,_⟩ := gaussian_cuts p
  refine ⟨P.value,P.mono,fun S hs t => ?_,fun S x k => ?_⟩
  · simp only [P.labels_value,← w]
  · rw [← w,P.selector S x k]

#print axioms gaussian_geometry
#print axioms gaussian_labels
#print axioms gaussian_triangle
end ATG.Geo
