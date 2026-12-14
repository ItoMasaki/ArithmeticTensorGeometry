import ComparePolynomial

/-! A comparison can be adjoined in at least one orientation while a
specified non-comparison survives. Nonzero common factors take the place
of denominators, so the construction stays in the original semiring. -/
namespace ATG.Strassen

variable {A : Type*} [CommSemiring A] {r : A → A → Prop} {a b c x y : A}

def Adjoin (r : A → A → Prop) (x y a b : A) : Prop :=
  ∃ t p q d, t ≠ 0 ∧ r (a*t) p ∧ Eval x y p q d ∧ r q (b*t)

namespace Adjoin
variable [Nontrivial A]

theorem extend (h : Laws r) (ab : r a b) : Adjoin r x y a b :=
  ⟨1,a,a,0,one_ne_zero,by simpa using h.refl a, .const _, by simpa using ab⟩

theorem chosen (h : Laws r) : Adjoin r x y x y :=
  ⟨1,x,y,1,one_ne_zero,by simpa using h.refl x, .var, by simpa using h.refl y⟩

variable [NoZeroDivisors A]

omit [Nontrivial A] in
theorem cancels : Cancels (Adjoin r x y) := by
  rintro a b c hc ⟨t,p,q,d,ht,left,e,right⟩
  exact ⟨c*t,p,q,d,mul_ne_zero hc ht, by rwa [← mul_assoc], e, by rwa [← mul_assoc]⟩

omit [Nontrivial A] in
theorem trans (h : Laws r) (ab : Adjoin r x y a b) (bc : Adjoin r x y b c) :
    Adjoin r x y a c := by
  obtain ⟨t,p,q,d,ht,left,e,right⟩ := ab
  by_cases hb : b = 0
  · rw [hb,zero_mul] at right
    exact ⟨t,p,q,d,ht,left,e,h.trans right (h.zero _)⟩
  obtain ⟨s,u,v,f,hs,lo,g,hi⟩ := bc
  refine ⟨b*t*s,_,_,_,mul_ne_zero (mul_ne_zero hb ht) hs,?_,e.mul g,?_⟩
  · rw [show a*(b*t*s) = a*t*(b*s) by ring]
    exact h.mul left lo
  · rw [show c*(b*t*s) = b*t*(c*s) by ring]
    exact h.mul right hi

theorem laws (h : Laws r) : Laws (Adjoin r x y) where
  refl _ := extend h (h.refl _)
  trans := trans h
  zero _ := extend h (h.zero _)
  unit ha := extend h (h.unit ha)
  bound a := by
    obtain ⟨n,hn⟩ := h.bound a
    exact ⟨n, extend h hn⟩
  add := by
    rintro a b c d ⟨t,p,q,j,ht,l,f,r₁⟩ ⟨s,u,v,k,hs,m,g,r₂⟩
    refine ⟨t*s,_,_,_,mul_ne_zero ht hs,?_,(f.mul (.const s)).add (g.mul (.const t)),?_⟩
    · rw [show (a+c)*(t*s) = a*t*s+c*s*t by ring]
      exact h.add (h.mul l (h.refl s)) (h.mul m (h.refl t))
    · rw [show (b+d)*(t*s) = b*t*s+d*s*t by ring]
      exact h.add (h.mul r₁ (h.refl s)) (h.mul r₂ (h.refl t))
  mul := by
    rintro a b c d ⟨t,p,q,j,ht,l,f,r₁⟩ ⟨s,u,v,k,hs,m,g,r₂⟩
    refine ⟨t*s,_,_,_,mul_ne_zero ht hs,?_,f.mul g,?_⟩
    · rw [show a*c*(t*s) = a*t*(c*s) by ring]
      exact h.mul l m
    · rw [show b*d*(t*s) = b*t*(d*s) by ring]
      exact h.mul r₁ r₂

/-- The two opposite extensions cannot both introduce a previously
absent comparison. The common multiplier is t*e + s*d. -/
theorem both (h : Laws r) (hc : Cancels r) (pos : PositiveSum A) (hx : x ≠ 0) (hy : y ≠ 0)
    (xy : Adjoin r x y a b) (yx : Adjoin r y x a b) : r a b := by
  obtain ⟨t,p,q,d,ht,l,f,r₁⟩ := xy
  obtain ⟨s,v,u,e,hs,m,g,r₂⟩ := yx
  by_cases hn : t*e+s*d = 0
  · have hd := (mul_eq_zero.mp (pos hn).2).resolve_left hs
    rw [(f.rigid pos hx hy).2 hd] at l
    exact hc ht (h.trans l r₁)
  apply hc hn
  rw [mul_add, mul_add, ← mul_assoc a t, ← mul_assoc a s, ← mul_assoc b t, ← mul_assoc b s]
  refine h.trans (h.add (h.mul l (h.refl e)) (h.mul m (h.refl d))) ?_
  rw [f.interchange g.symm]
  exact h.add (h.mul r₁ (h.refl e)) (h.mul r₂ (h.refl d))

#print axioms laws
#print axioms both
end Adjoin
end ATG.Strassen
