import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Ordinary spectral points on a commutative semiring. In the tensor
application addition is block sum, multiplication is the grouped tensor
product, and r a b means that b restricts to a. -/
namespace ATG.Strassen

variable {A : Type*} [CommSemiring A]

/-- The underlying preorder need not be total or cancellative. -/
structure Laws (r : A → A → Prop) : Prop where
  refl : ∀ a, r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
  add : ∀ {a b c d}, r a b → r c d → r (a+c) (b+d)
  mul : ∀ {a b c d}, r a b → r c d → r (a*c) (b*d)
  zero : ∀ a, r 0 a
  unit : ∀ {a}, a ≠ 0 → r 1 a
  bound : ∀ a, ∃ n : ℕ, r a n

def Cancels (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c⦄, c ≠ 0 → r (a*c) (b*c) → r a b

/-- The whole family of monotone homomorphisms, with the topology of
pointwise convergence described by the range of val. -/
structure Point (r : A → A → Prop) where
  val : A →+* ℝ
  mono : ∀ {a b}, r a b → val a ≤ val b

variable {r : A → A → Prop}

theorem Point.nonneg (f : Point r) (h : Laws r) (a : A) : 0 ≤ f.val a := by
  simpa using f.mono (h.zero a)

theorem Point.lower (f : Point r) (h : Laws r) {a : A} (ha : a ≠ 0) : 1 ≤ f.val a := by
  simpa using f.mono (h.unit ha)

theorem Laws.power (h : Laws r) {a b : A} (hab : r a b) (n : ℕ) : r (a^n) (b^n) := by
  induction n with
  | zero => simpa using h.refl 1
  | succ n ih => rw [pow_succ,pow_succ]; exact h.mul ih hab

end ATG.Strassen
