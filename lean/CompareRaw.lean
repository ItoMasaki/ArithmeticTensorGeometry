import LiftCore

/-! Coordinate tensors over a field. Test contracts against one linear
form at each site. Res is a single restriction, with no extra copies. -/
noncomputable section
namespace ATG.Ordinary
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

structure Raw (ι K : Type) [Field K] where
  axis : ι → Type
  finite : ∀ i, Fintype (axis i)
  entry : Key axis → K

attribute [instance] Raw.finite

namespace Raw
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

def ofData {A : ι → Type} [∀ i, Fintype (A i)] (Z : Data K A) : Raw ι K :=
  ⟨A, inferInstance, Z⟩

def test (X : Raw ι K) (f : (i : ι) → X.axis i → K) : K :=
  ∑ x, X.entry x * ∏ i, f i (x i)

def Res (X Y : Raw ι K) : Prop :=
  ∃ F : (i : ι) → X.axis i → Y.axis i → K,
    ∀ x, X.entry x = Y.test (fun i y => F i (x i) y)

def scatter (X : Raw ι K) {B : ι → Type} (e : ∀ i, X.axis i → B i)
    (z : Key B) : K :=
  X.test (fun i x => if z i = e i x then 1 else 0)

instance : Zero (Raw ι K) := ⟨⟨fun _ => Empty, fun _ => inferInstance, fun _ => 0⟩⟩
instance : One (Raw ι K) := ⟨⟨fun _ => Unit, fun _ => inferInstance, fun _ => 1⟩⟩

instance : Add (Raw ι K) := ⟨fun X Y =>
  ⟨fun i => X.axis i ⊕ Y.axis i, fun _ => inferInstance, fun z =>
    X.scatter (fun _ => Sum.inl) z + Y.scatter (fun _ => Sum.inr) z⟩⟩

instance : Mul (Raw ι K) := ⟨fun X Y =>
  ⟨fun i => X.axis i × Y.axis i, fun _ => inferInstance, fun z =>
    X.entry (fun i => (z i).1) * Y.entry (fun i => (z i).2)⟩⟩

def copies (X : Raw ι K) (J : Type) [Fintype J] : Raw ι K :=
  ⟨fun i => J × X.axis i, fun _ => inferInstance, fun z =>
    ∑ j : J, X.scatter (fun _ a => (j,a)) z⟩

def tensorPow (X : Raw ι K) (n : ℕ) : Raw ι K :=
  ⟨Axis X.axis n, fun _ => inferInstance, fun x => ∏ j, X.entry (fun i => x i j)⟩

end Raw
end ATG.Ordinary
