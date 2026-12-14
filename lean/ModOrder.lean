import ModHeight

/-! Coordinate definition of modular comparison. A shared index j selects a
direct-sum copy and is contracted at every site. We use the cofinal copy
exponents 1/r, so the count check involves only natural numbers. -/

noncomputable section
namespace ATG.ModOrder
open Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    {J : Type} [Fintype J]

abbrev Key (A : ι → Type) := (i : ι) → A i
abbrev Tensor (A : ι → Type) := Key A → ℚ
abbrev Axis (A : ι → Type) (n : ℕ) (i : ι) := Fin n → A i

def power (X : Tensor A) (n : ℕ) : Tensor (Axis A n) :=
  fun x => ∏ j, X (fun i => x i j)

abbrev Maps (A B : ι → Type) (J : Type) := (i : ι) → J → A i → B i → ℚ

def run (f : Maps A B J) (Y : Tensor B) : Tensor A :=
  fun x => ∑ j, ∑ y : Key B, (∏ i, f i j (x i) (y i)) * Y y

def Bounded (h : ℕ) (f : Maps A B J) : Prop :=
  ∀ i j x y, Height h (f i j x y)

def Close (h : ℕ) (x y : ℚ) : Prop :=
  ∃ g l : ℚ, High h g ∧ Low h l ∧ x = y + g + l

def Accuracy (h : ℕ) (X P : Tensor A) : Prop := ∀ x, Close h (X x) (P x)

def Dyadic (X : Tensor A) : Prop := ∃ h, ∀ x, Height h (X x)

def Test (X : Tensor A) (Y : Tensor B) (r c K n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : Maps (Axis A n) (Axis B n) J),
    Fintype.card J ^ r ≤ 2 ^ n ∧ Bounded (K*n) f ∧
    Accuracy (c*n) (power X n) (run f (power Y n))

/-- On a fixed set of at least two sites this is the paper's dyadic relation.
The formula also makes sense on smaller index sets. -/
def Rel (X : Tensor A) (Y : Tensor B) : Prop :=
  Dyadic X ∧ Dyadic Y ∧ ∀ r : ℕ, 0 < r → ∀ c : ℕ, 0 < c →
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, Test X Y r c K n

end ATG.ModOrder
