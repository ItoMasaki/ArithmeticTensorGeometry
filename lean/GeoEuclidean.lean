import GeoMean
import GeoRadial
import GeoWeighted

/-! A simultaneous cut representation from a symmetric projection
law. Pair widths agree with distance. A concrete rotation-invariant
law exists on every nontrivial finite dimensional real inner product space. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset MeasureTheory
open scoped InnerProductSpace

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def support (p : ι → E) (s : Finset ι) (hs : s.Nonempty) (z : E) : ℝ :=
  s.sup' hs (fun i => ⟪z,p i⟫_ℝ)

theorem projections (μ : Measure E) (c : ℝ) (hc : 0 ≤ c)
    (int : ∀ v : E, Integrable (fun z => ⟪z,v⟫_ℝ) μ)
    (norm : ∀ v : E, c * (∫ z, |⟪z,v⟫_ℝ| ∂μ) = 2 * ‖v‖)
    (neg : MeasurePreserving (fun z : E => -z) μ μ) (p : ι → E) :
    ∃ P : Cuts ι, (∀ (s : Finset ι) (hs : s.Nonempty),
      width P.w s = c * ∫ z, support p s hs z ∂μ) ∧
      ∀ i j, width P.w {i,j} = dist (p i) (p j) := by
  let x := fun (z : E) i => ⟪z,p i⟫_ℝ
  let e := (LinearIsometryEquiv.neg ℝ (E := E)).toMeasurableEquiv
  have symm (z i) : x (e z) i = -x z i := inner_neg_left _ _
  obtain ⟨w,nn,off,eq⟩ := mean_weights μ x (fun i => int (p i)) e neg symm c hc
  refine ⟨⟨w,nn,off⟩,eq,fun i j => ?_⟩
  have h : ({i,j} : Finset ι).Nonempty := by simp
  have pair := integral_range μ x (fun i => int (p i)) e neg symm {i,j} h
  have line (z : E) :
      ({i,j} : Finset ι).sup' h (x z) - ({i,j} : Finset ι).inf' h (x z) =
        |⟪z,p i - p j⟫_ℝ| := by rw [range_pair,inner_sub_right]
  simp only [line] at pair
  change width w {i,j} = _
  rw [width,eq _ h,dist_eq_norm]
  have hn := norm (p i - p j)
  rw [pair] at hn
  linarith only [hn]

theorem euclidean (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ μ : Measure E, ∃ c : ℝ, 0 < c ∧ ∀ p : ι → E,
      ∃ P : Cuts ι, (∀ (s : Finset ι) (hs : s.Nonempty),
        width P.w s = c * ∫ z, support p s hs z ∂μ) ∧
        ∀ i j, width P.w {i,j} = dist (p i) (p j) := by
  obtain ⟨μ,a,ha,int,moment,neg⟩ := radial E
  refine ⟨μ,2*a,by positivity,projections μ _ (by positivity) int (fun v => ?_) neg⟩
  rw [mul_assoc,moment]

#print axioms projections
#print axioms euclidean
end ATG.Geo
