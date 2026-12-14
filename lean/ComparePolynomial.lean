import CompareBase

/-! Adjoining one comparison, following the order-extension argument of
Fritz, Abstract Vergleichsstellensätze I, §§5–6. A pair of polynomial
values and a divided difference are constructed together. The interchange
identity below is valid without subtracting or cancelling additive terms. -/
namespace ATG.Strassen

variable {A : Type*} [CommSemiring A] {x y p q d u v e : A}

/-- Eval x y p q d evaluates an expression at x and y, with d the
coefficient of the difference. The constructors require only + and *. -/
inductive Eval (x y : A) : A → A → A → Prop
  | const (a : A) : Eval x y a a 0
  | var : Eval x y x y 1
  | add {p q d u v e} : Eval x y p q d → Eval x y u v e →
      Eval x y (p+u) (q+v) (d+e)
  | mul {p q d u v e} : Eval x y p q d → Eval x y u v e →
      Eval x y (p*u) (q*v) (d*u+q*e)

namespace Eval

theorem symm (h : Eval x y p q d) : Eval y x q p d := by
  induction h with
  | const => exact .const _
  | var => exact .var
  | add _ _ i j => exact i.add j
  | @mul p q d u v e _ _ i j =>
    convert j.mul i using 1 <;> ring

/-- Substitution of any other triple satisfying the difference equation. -/
theorem exchange (h : Eval x y p q d) (rel : x*e + v = y*e + u) :
    p*e + v*d = q*e + u*d := by
  induction h with
  | const => simp
  | var => simpa using rel
  | @add a b c f g l _ _ i j =>
    calc
      _ = (a*e + v*c) + (f*e + v*l) := by ring
      _ = _ := by rw [i,j]; ring
  | @mul a b c f g l _ _ i j =>
    calc
      _ = (a*e + v*c)*f + b*(v*l) := by ring
      _ = (b*e + u*c)*f + b*(v*l) := by rw [i]
      _ = b*(f*e + v*l) + u*c*f := by ring
      _ = _ := by rw [j]; ring

theorem interchange (h : Eval x y p q d) (g : Eval x y u v e) :
    p*e + v*d = q*e + u*d := by
  apply h.exchange
  have step := g.exchange (u := x) (v := y) (e := 1) (by ring)
  simpa only [mul_one, add_comm, mul_comm] using step.symm

end Eval

/-- A failed comparison in a bounded preorder rules out 1 ≤ 0.
It also rules out a nonzero summand of zero. -/
theorem proper {r : A → A → Prop} (h : Laws r) {a b : A} (bad : ¬ r a b) : ¬ r 1 0 := by
  intro collapse
  apply bad
  exact h.trans (by simpa using h.mul (h.refl a) collapse : r a 0) (h.zero b)

def PositiveSum (A : Type*) [CommSemiring A] : Prop :=
  ∀ ⦃a b : A⦄, a+b = 0 → a = 0 ∧ b = 0

theorem positive_sum {r : A → A → Prop} (h : Laws r) {a b : A} (bad : ¬ r a b) :
    PositiveSum A := by
  have first (u v : A) (eq : u+v = 0) : u = 0 := by
    by_contra hn
    exact proper h bad (h.trans (h.unit hn) (by simpa [eq] using h.add (h.refl u) (h.zero v)))
  intro u v eq
  exact ⟨first u v eq, first v u ((add_comm _ _).trans eq)⟩

variable [NoZeroDivisors A] [Nontrivial A]

theorem Eval.rigid (h : Eval x y p q d) (pos : PositiveSum A) (hx : x ≠ 0) (hy : y ≠ 0) :
    (p = 0 ↔ q = 0) ∧ (d = 0 → p = q) := by
  have addz (a b : A) : a+b = 0 ↔ a = 0 ∧ b = 0 :=
    ⟨fun eq => pos eq, by rintro ⟨rfl,rfl⟩; simp⟩
  induction h with
  | const => simp
  | var => simp [hx,hy]
  | add _ _ i j =>
    exact ⟨by rw [addz,addz,i.1,j.1],fun h => congrArg₂ (· + ·) (i.2 (pos h).1) (j.2 (pos h).2)⟩
  | @mul a b c f g l _ _ i j =>
    refine ⟨by rw [mul_eq_zero,mul_eq_zero,i.1,j.1],fun he => ?_⟩
    rcases (pos he) with ⟨hc,hl⟩
    rcases mul_eq_zero.mp hc with h|h
    · rcases mul_eq_zero.mp hl with k|k
      · simp [k,i.1.mpr k]
      · rw [i.2 h,j.2 k]
    · simp [h,j.1.mp h]

#print axioms Eval.interchange
#print axioms Eval.rigid
end ATG.Strassen
