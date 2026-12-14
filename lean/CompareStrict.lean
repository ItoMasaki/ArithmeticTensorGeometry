import CompareAdjoin
import CompareZorn
import CompareValue
import CompareCatalyst

/-! Strict spectral comparison. First cancel common factors by recording
a catalyst, then separate a failed comparison by a total preorder. The
latter has a real point by the rational-cut construction. In particular
the copy bound is independent of the exponent. -/
namespace ATG.Strassen

variable {A : Type*} [CommSemiring A] [Nontrivial A] [NoZeroDivisors A]
  {r : A → A → Prop} {a b : A}

theorem total_extension (h : Laws r) (hc : Cancels r) (bad : ¬ r a b) :
    ∃ s : A → A → Prop, Laws s ∧ Cancels s ∧ (∀ x y, r x y → s x y) ∧ ¬ s a b ∧
      ∀ x y, s x y ∨ s y x := by
  obtain ⟨s,hs,cs,rs,bs,maxs⟩ := maximal_extension h hc bad
  refine ⟨s,hs,cs,rs,bs,fun x y => ?_⟩
  by_contra! no
  have forced {u v : A} (uv : ¬ s u v) : Adjoin s u v a b := by
    by_contra avoid
    exact uv (maxs (Adjoin s u v) (Adjoin.laws hs) Adjoin.cancels
      (fun _ _ => Adjoin.extend hs) avoid u v (Adjoin.chosen hs))
  have hx : x ≠ 0 := fun eq => no.1 (eq.symm ▸ hs.zero y)
  have hy : y ≠ 0 := fun eq => no.2 (eq.symm ▸ hs.zero x)
  exact bs (Adjoin.both hs cs (positive_sum hs bs) hx hy (forced no.1) (forced no.2))

/-- Separation for a nonzero right hand side. The total preorder can
identify distinct elements, so the separating point gives a weak inequality. -/
theorem separate (h : Laws r) (nz : ∀ m : ℕ, m ≠ 0 → (m:A) ≠ 0)
    (hb : b ≠ 0) (bad : ¬ Cat r a b) : ∃ f : Point r, f.val b ≤ f.val a := by
  obtain ⟨s,hs,cs,rs,bs,total⟩ := total_extension (Cat.laws h) Cat.cancels bad
  obtain ⟨g⟩ := real_point hs total (nat_reflect hs cs hb bs nz)
  exact ⟨⟨g.val, fun {x y} xy => g.mono (rs x y (Cat.extend h xy))⟩,
    g.mono ((total a b).resolve_left bs)⟩

theorem catalyst (h : Laws r) (nz : ∀ m : ℕ, m ≠ 0 → (m:A) ≠ 0)
    (hb : b ≠ 0) (strict : ∀ f : Point r, f.val a < f.val b) : Cat r a b := by
  by_contra bad
  obtain ⟨f,hf⟩ := separate h nz hb bad
  exact (not_lt.mpr hf) (strict f)

/-- The constant is chosen once, before quantifying over powers. -/
theorem strict_comparison (h : Laws r) (nz : ∀ m : ℕ, m ≠ 0 → (m:A) ≠ 0)
    (hb : b ≠ 0) (strict : ∀ f : Point r, f.val a < f.val b) :
    ∃ C : ℕ, ∀ n : ℕ, r (a^n) ((C:A)*b^n) :=
  Cat.powers h (catalyst h nz hb strict)

theorem has_point (h : Laws r) (nz : ∀ m : ℕ, m ≠ 0 → (m:A) ≠ 0)
    (nat : ∀ m n : ℕ, r (m:A) n → m ≤ n) : Nonempty (Point r) := by
  by_contra no
  obtain ⟨C, powers⟩ := strict_comparison (a := (2:A)) h nz one_ne_zero
    (fun f => (no ⟨f⟩).elim)
  have bound : 2^C ≤ C := nat (2^C) C (by simpa using powers C)
  exact (not_lt.mpr bound) Nat.lt_two_pow_self

#print axioms total_extension
#print axioms separate
#print axioms catalyst
#print axioms strict_comparison
#print axioms has_point
end ATG.Strassen
