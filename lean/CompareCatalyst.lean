import CompareBase

/-! Saturating a comparison by nonzero catalysts preserves the comparison
laws. One witness can be reused at every power, so the resulting overhead
is bounded independently of the exponent. -/
namespace ATG.Strassen

variable {A : Type*} [CommSemiring A] {r : A → A → Prop} {a b : A}

def Cat (r : A → A → Prop) (a b : A) : Prop :=
  ∃ c, c ≠ 0 ∧ r (a*c) (b*c)

theorem Cat.extend [Nontrivial A] (h : Laws r) (hab : r a b) : Cat r a b :=
  ⟨1,one_ne_zero,h.mul hab (h.refl 1)⟩

theorem Cat.cancels [NoZeroDivisors A] : Cancels (Cat r) := by
  rintro a b c hc ⟨d,hd,H⟩
  exact ⟨c*d,mul_ne_zero hc hd,by simpa only [mul_assoc] using H⟩

theorem Cat.laws [NoZeroDivisors A] [Nontrivial A] (h : Laws r) : Laws (Cat r) where
  refl a := Cat.extend h (h.refl a)
  trans := by
    rintro a b c ⟨s,hs,ab⟩ ⟨t,ht,bc⟩
    refine ⟨s*t,mul_ne_zero hs ht,h.trans (b := b*(s*t)) ?_ ?_⟩
    · simpa only [mul_assoc] using h.mul ab (h.refl t)
    · rw [mul_comm s t]
      simpa only [mul_assoc] using h.mul bc (h.refl s)
  add := by
    rintro a b c d ⟨s,hs,ab⟩ ⟨t,ht,cd⟩
    refine ⟨s*t,mul_ne_zero hs ht,?_⟩
    rw [add_mul,add_mul]
    apply h.add
    · simpa only [mul_assoc] using h.mul ab (h.refl t)
    · rw [mul_comm s t]
      simpa only [mul_assoc] using h.mul cd (h.refl s)
  mul := by
    rintro a b c d ⟨s,hs,ab⟩ ⟨t,ht,cd⟩
    refine ⟨s*t,mul_ne_zero hs ht,?_⟩
    rw [mul_mul_mul_comm a c s t,mul_mul_mul_comm b d s t]
    exact h.mul ab cd
  zero a := Cat.extend h (h.zero a)
  unit ha := Cat.extend h (h.unit ha)
  bound a := by
    obtain ⟨n,hn⟩ := h.bound a
    exact ⟨n,Cat.extend h hn⟩

/-- An independent tensor power of the catalyst is never needed. -/
theorem Cat.reuse (h : Laws r) {s : A} (hab : r (a*s) (b*s)) (n : ℕ) :
    r (a^n*s) (b^n*s) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact h.refl _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine h.trans (b := a^n*b*s) ?_ ?_
    · simpa only [mul_assoc] using h.mul (h.refl (a^n)) hab
    · rw [mul_right_comm (a^n) b s,mul_right_comm (b^n) b s]
      exact h.mul ih (h.refl b)

theorem Cat.powers (h : Laws r) (hab : Cat r a b) :
    ∃ C : ℕ, ∀ n : ℕ, r (a^n) ((C:A)*b^n) := by
  obtain ⟨s,hs,ab⟩ := hab
  obtain ⟨C,hC⟩ := h.bound s
  refine ⟨C,fun n => h.trans (h.trans ?_ (Cat.reuse h ab n)) ?_⟩
  · simpa only [mul_one] using h.mul (h.refl (a^n)) (h.unit hs)
  · rw [mul_comm (C:A)]
    exact h.mul (h.refl (b^n)) hC

#print axioms Cat.extend
#print axioms Cat.cancels
#print axioms Cat.laws
#print axioms Cat.reuse
#print axioms Cat.powers
end ATG.Strassen
