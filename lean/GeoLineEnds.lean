import GeoWeighted

/-! Each label has two fixed readers. On every positive-weight cut
that splits its support, the first reader is on the left and the second
on the right. -/
namespace ATG.Geo
open Finset

variable {ι I : Type} [Fintype ι]

def Oriented (P : Cuts ι) (S : I → Finset ι) (a b : I → ι) : Prop :=
  ∀ L, 0 < P.w L → ∀ i, Cross L (S i) → a i ∈ L ∧ b i ∉ L

/-- Minimum and maximum readers work simultaneously for all positive
gaps, including in the presence of ties and repeated supports. -/
theorem line_oriented [DecidableEq ι] (z : ι → ℝ) (S : I → Finset ι)
    (hs : ∀ i, (S i).Nonempty) :
    ∃ a b : I → ι, (∀ i, a i ∈ S i) ∧ (∀ i, b i ∈ S i) ∧ Oriented (line z) S a b := by
  choose a ha lo using fun i => exists_min_image (S i) z (hs i)
  choose b hb hi using fun i => exists_max_image (S i) z (hs i)
  refine ⟨a,b,ha,hb,?_⟩
  intro L hL i
  have gap_ne : gap z L ≠ 0 := hL.ne'
  rintro ⟨⟨u,hu,huL⟩,v,hv,hvL⟩
  refine ⟨?_,fun hbL => (not_lt_of_ge (hi i v hv)) (gap_lt gap_ne hbL hvL)⟩
  by_contra haL
  exact (not_lt_of_ge (lo i u hu)) (gap_lt gap_ne huL haL)

#print axioms line_oriented
end ATG.Geo
