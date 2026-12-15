import GeoCut

/-! A slice fixes one direction. The other factor is constant under
changes of that coordinate. The Gram entry below sums once over each
column of the flattening, using the first row as a representative. -/
noncomputable section
namespace ATG.Slices
open ATG.ModOrder Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}

def HasSlices {R : Type} [Semiring R] (X : Key A → R) (J : ι → Type)
    [∀ i, Fintype (J i)] : Prop :=
  ∃ (f : (i : ι) → J i → A i → R) (g : (i : ι) → J i → Key A → R),
    (∀ i j x c, g i j (Function.update x i c) = g i j x) ∧
      ∀ x, X x = ∑ i, ∑ j, f i j (x i) * g i j x

variable [∀ i, Fintype (A i)]

def mass (X : Key A → ℝ) : ℝ := ∑ x, X x * X x

def Isotropic (X : Key A → ℝ) : Prop :=
  ∀ i (a b : A i), (∑ x : Key A, if x i = a then X x * X (Function.update x i b) else 0) =
    if a = b then mass X / (Fintype.card (A i) : ℝ) else 0

end ATG.Slices
