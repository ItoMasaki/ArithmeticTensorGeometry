import MixedLower

/-! Contracting a four-site diagonal with a ternary vector leaves a
signed three-site diagonal on its support. Signs do not change the
one-site Gram matrices, so the mixed slice bound applies directly. -/
noncomputable section
namespace ATG.Partition
open ATG.ModOrder ATG.Slices Finset
open scoped Classical

variable {D : Type}

def signedDiag (w : D → ℤ) : Tensor (fun _ : Fin 3 => D) :=
  fun x => if ∀ i, x i = x 0 then (w (x 0) : ℚ) else 0

variable [Fintype D] {w : D → ℤ}

private theorem signed_gram (hw : Ternary w) (nz : ∀ a, w a ≠ 0)
    (i : Fin 3) (a b : D) :
    let X := fun x => (signedDiag w x : ℝ)
    (∑ x : Fin 3 → D, if x i = a then X x * X (Function.update x i b) else 0) =
      if a = b then 1 else 0 := by
  intro X
  rw [Fintype.sum_eq_single (fun _ => a)]
  · by_cases e : a = b
    · subst b
      have upd : Function.update (fun _ : Fin 3 => a) i a = fun _ => a :=
        Function.update_eq_self_iff.mpr rfl
      have sign : w a = 1 ∨ w a = -1 := by
        obtain ⟨_,_⟩ := abs_le.mp (hw a)
        have ne := nz a
        omega
      rcases sign with h | h <;> simp [X,signedDiag,upd,h]
    · obtain ⟨j,hj⟩ := exists_ne i
      let y := Function.update (fun _ : Fin 3 => a) i b
      have bad : ¬ ∀ k, y k = y 0 := by
        intro h
        exact e (by simpa [y,hj] using (h j).trans (h i).symm)
      have zero : X y = 0 := by simp [X,signedDiag,bad]
      simp [e,show X (Function.update (fun _ => a) i b) = 0 from zero]
  · intro x hx
    by_cases eq : x i = a
    · have bad : ¬ ∀ k, x k = x 0 := by
        intro h
        exact hx (funext fun k => (h k).trans ((h i).symm.trans eq))
      simp [X,signedDiag,bad]
    · simp [eq]

private theorem signed_mass (hw : Ternary w) (nz : ∀ a, w a ≠ 0) :
    mass (fun x => (signedDiag w x : ℝ)) = Fintype.card D := by
  let X := fun x => (signedDiag w x : ℝ)
  calc
    _ = ∑ a : D, ∑ x : Fin 3 → D, if x 0 = a then
        X x * X (Function.update x 0 a) else 0 := by
      rw [sum_comm]
      simp [mass,X]
    _ = _ := by simp [X,signed_gram hw nz]

theorem signed_mixed {J : Fin 3 → Type} [∀ i, Fintype (J i)] {h q : ℕ}
    {Y : Tensor (fun _ : Fin 3 => D)} (hw : Ternary w) (nz : ∀ a, w a ≠ 0)
    (dec : BoundedSlices Y J (fun _ => h)) (acc : Accuracy q (signedDiag w) Y)
    (tiny : Fintype.card D ^ 3 < 2^q) :
    Fintype.card D ≤ (∑ i, Fintype.card (J i)) * (2*h + Nat.clog 2 (Fintype.card D) + 1) := by
  cases isEmpty_or_nonempty D with
  | inl empty => simp
  | inr nonempty =>
    have pos : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have iso : Isotropic (fun x => (signedDiag w x : ℝ)) := by
      intro i a b
      rw [signed_mass hw nz,div_self pos.ne']
      exact signed_gram hw nz i a b
    have ht (x) : Height 0 (signedDiag w x) := by
      unfold signedDiag
      split
      · exact hw.height _
      · exact Height.zero _
    have size : Fintype.card (Key (fun _ : Fin 3 => D)) < 2^q := by
      simpa only [Key,Fintype.card_fun,Fintype.card_fin] using tiny
    have lower := mixed_bits _ _ _ (mixed_lower iso (by rwa [signed_mass hw nz]) ht dec acc size)
    rw [← sum_div, le_div_iff₀ pos, one_mul] at lower
    rw [sum_mul]
    exact_mod_cast lower

#print axioms signed_mixed
end ATG.Partition
