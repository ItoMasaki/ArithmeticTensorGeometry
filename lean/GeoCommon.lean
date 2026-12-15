import GeoExtension

/-! A single price specification for all finite families. The width
function is fixed before any labels, selector size or arity are chosen.
The target may have no labels. A supply has at least one branch. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {ι I : Type} [Fintype ι] [DecidableEq ι]

inductive Prescribed (W : Finset ι → ℝ) : Based ι → ℝ → Prop
  | labels {A : Type} [Fintype A] [DecidableEq A] (T : A → Finset ι) (t : A → ℕ) :
      Prescribed W (target T t) (∑ a, (t a : ℝ) * W (T a))
  | branches {A : Type} [Fintype A] [Nonempty A] (S : A → Finset ι) (x : A → ℕ) (k : ℕ) :
      Prescribed W (supply S x k) (sumPrice (fun i => W (S i)) x (W univ) + k * W univ)

/-- Check comparisons even when the two prices use different families
or different presentations of the same based tensor. -/
structure OrderedPrices (W : Finset ι → ℝ) : Prop where
  nonneg : ∀ {X r}, Prescribed W X r → 0 ≤ r
  compare : ∀ {X Y r s}, Prescribed W X r → Prescribed W Y s → X ≤ Y → r ≤ s

/-- The evaluation H is independent of the family used in either law. -/
structure CommonFlat (W : Finset ι → ℝ) (H : Based ι → ℝ) : Prop where
  mono : Monotone H
  nonneg : ∀ X, 0 ≤ H X
  exact_price : ∀ {X r}, Prescribed W X r → H X = r

namespace CommonFlat
variable {W : Finset ι → ℝ} {H : Based ι → ℝ} (h : CommonFlat W H)
include h

theorem ordered : OrderedPrices W where
  nonneg p := (h.nonneg _).trans_eq (h.exact_price p)
  compare p q le := by rw [← h.exact_price p,← h.exact_price q]; exact h.mono le

theorem on_target [Fintype I] [DecidableEq I] (S : I → Finset ι) (t : I → ℕ) :
    H (target S t) = ∑ i, (t i : ℝ) * W (S i) :=
  h.exact_price (.labels S t)

theorem on_supply [Fintype I] [Nonempty I] (S : I → Finset ι) (x : I → ℕ) (k : ℕ) :
    H (supply S x k) = sumPrice (fun i => W (S i)) x (W univ) + k * W univ :=
  h.exact_price (.branches S x k)

theorem width_nonneg (s : Finset ι) : 0 ≤ W s := by
  simpa using h.ordered.nonneg (.labels (fun _ : Unit => s) (fun _ => 1))

/-- Restrict the laws to a family, leaving the entire function H unchanged. -/
def toFlat [Fintype I] [DecidableEq I] [Nonempty I] (S : I → Finset ι) :
    Flat S (fun i => W (S i)) (W univ) where
  H := H
  mono := h.mono
  scale := W univ
  nonneg := h.width_nonneg _
  on_target := h.on_target S
  on_supply := h.on_supply S

theorem simultaneous :
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (S : J → Finset ι),
      ∃ F : Flat S (fun i => W (S i)) (W univ), F.H = H ∧ F.scale = W univ :=
  fun _ _ _ _ S => ⟨h.toFlat S,rfl,rfl⟩

#print axioms ordered
#print axioms toFlat
#print axioms simultaneous
end CommonFlat
end ATG.Geo
