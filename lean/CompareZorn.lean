import CompareBase
import Mathlib.Order.Zorn
import Mathlib.Tactic.Ring

/-! Maximal separating extensions and reflection of scalar order.
We keep the separating pair fixed so that unions of chains preserve
the strict exclusion as well as multiplicative cancellation. -/

namespace ATG.Strassen

variable {A : Type*} [CommSemiring A] {r : A → A → Prop}

/-- Extend a cancellative preorder maximally while excluding one comparison. -/
theorem maximal_extension (h : Laws r) (hc : Cancels r) {x y : A} (bad : ¬ r x y) :
    ∃ s : A → A → Prop, Laws s ∧ Cancels s ∧ (∀ a b, r a b → s a b) ∧ ¬s x y ∧
      ∀ t : A → A → Prop, Laws t → Cancels t → (∀ a b, s a b → t a b) → ¬ t x y →
        ∀ a b, t a b → s a b := by
  let S : Set (A → A → Prop) := {s | Laws s ∧ Cancels s ∧ ¬s x y}
  suffices ∃ s, r ≤ s ∧ Maximal (· ∈ S) s by
    obtain ⟨s,rs,⟨hs,cs,bs⟩,maxs⟩ := this
    exact ⟨s,hs,cs,rs,bs,fun t ht ct st bt => @maxs t ⟨ht,ct,bt⟩ st⟩
  refine zorn_le_nonempty₀ S ?_ r ⟨h,hc,bad⟩
  intro C sub chain u hu
  let v : A → A → Prop := fun a b => ∃ s ∈ C, s a b
  have uv : u ≤ v := fun _ _ hp => ⟨u,hu,hp⟩
  have both {a b c d : A} (p : v a b) (q : v c d) :
      ∃ s ∈ C, s a b ∧ s c d := by
    obtain ⟨s,hs,p⟩ := p
    obtain ⟨t,ht,q⟩ := q
    rcases chain.total hs ht with st | ts
    · exact ⟨t,ht,st a b p,q⟩
    · exact ⟨s,hs,p,ts c d q⟩
  have lu : Laws u := (sub hu).1
  refine ⟨v,⟨?_,?_,?_⟩,fun s hs _ _ hp => ⟨s,hs,hp⟩⟩
  · refine ⟨fun a => uv _ _ (lu.refl a),?_,?_,?_,fun a => uv _ _ (lu.zero a),
      fun ha => uv _ _ (lu.unit ha),?_⟩
    · intro a b c p q
      obtain ⟨s,hs,p,q⟩ := both p q
      exact ⟨s,hs,(sub hs).1.trans p q⟩
    · intro a b c d p q
      obtain ⟨s,hs,p,q⟩ := both p q
      exact ⟨s,hs,(sub hs).1.add p q⟩
    · intro a b c d p q
      obtain ⟨s,hs,p,q⟩ := both p q
      exact ⟨s,hs,(sub hs).1.mul p q⟩
    · intro a
      obtain ⟨n,hn⟩ := lu.bound a
      exact ⟨n,uv _ _ hn⟩
  · rintro a b c ne ⟨s,hs,p⟩
    exact ⟨s,hs,(sub hs).2.1 ne p⟩
  · rintro ⟨s,hs,p⟩
    exact (sub hs).2.2 p

/-- A homogeneous form of the Bernoulli bound. -/
private theorem double_pow_le (n : ℕ) (hn : n ≠ 0) :
    2 * n^n ≤ (n+1)^n := by
  have h (m : ℕ) : n^m * (n+m) ≤ n * (n+1)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        n^(m+1) * (n+m.succ)
            ≤ n^m * (n+m) * (n+1) := by
              rw [pow_succ, Nat.succ_eq_add_one]
              calc
                _ ≤ n^m*n*(n+(m+1)) + n^m*m := Nat.le_add_right _ _
                _ = _ := by ring
        _ ≤ n * (n+1)^m * (n+1) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ,mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  calc
    n * (2*n^n) = n^n * (n+n) := by ring
    _ ≤ _ := h n

/-- A cancellative comparison separating a pair with nonzero right side
reflects the usual order on natural scalars. -/
theorem nat_reflect (h : Laws r) (hc : Cancels r) {x y : A}
    (hy : y ≠ 0) (bad : ¬ r x y) (nz : ∀ m : ℕ, m ≠ 0 → (m:A) ≠ 0) :
    ∀ m n : ℕ, r (m:A) n → m ≤ n := by
  have mono {m n : ℕ} (mn : m ≤ n) : r (m:A) n := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le mn
    simpa only [Nat.cast_add,add_zero] using h.add (h.refl (m:A)) (h.zero (d:A))
  intro m n p
  by_contra gt
  have step : r ((↑(n+1:ℕ)):A) n := h.trans (mono (by omega)) p
  have two : r (1+1) 1 := by
    by_cases hn : n = 0
    · subst n
      have one : r 1 0 := by simpa using step
      simpa using h.add (h.refl 1) one
    · have e := h.trans (mono (double_pow_le n hn)) (by
        simpa only [Nat.cast_pow] using h.power step n : r (↑((n+1)^n:ℕ)) (↑(n^n:ℕ)))
      apply hc (nz (n^n) (pow_ne_zero n hn))
      simpa only [Nat.cast_mul,Nat.cast_ofNat,one_add_one_eq_two,one_mul] using e
  have collapse (a : ℕ) : r (a:A) 1 := by
    induction a with
    | zero => simpa using h.zero 1
    | succ a ih => rw [Nat.cast_succ]; exact h.trans (h.add ih (h.refl 1)) two
  obtain ⟨a,ha⟩ := h.bound x
  exact bad (h.trans ha (h.trans (collapse a) (h.unit hy)))

#print axioms maximal_extension
#print axioms nat_reflect
end ATG.Strassen
