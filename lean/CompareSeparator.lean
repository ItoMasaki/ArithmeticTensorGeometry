import CompareBase

/-! Polynomial separation of a spectral point from the complement
of a closed neighborhood on finitely many coordinates. Clearing a common denominator gives
two expressions in the semiring. Their difference after evaluation
is a sum of squared distances minus a fixed threshold. -/
namespace ATG.Strassen
open Finset

variable {A : Type*} [CommSemiring A] {r : A → A → Prop}

/-- One inequality holds at f and reverses at every homomorphism
which is farther than δ from f on at least one coordinate in F. -/
theorem polynomial_separate (ha : Laws r) (f : Point r) (F : Finset A)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ x y : A, f.val y < f.val x ∧ ∀ g : A →+* ℝ,
      (∃ a ∈ F, δ < |g a - f.val a|) → g x < g y := by
  obtain ⟨m,hm⟩ := exists_nat_gt (((F.card : ℝ) + 3) / δ)
  have big := (div_lt_iff₀ hd).mp hm
  let n (a : A) : ℕ := ⌊(m : ℝ) * f.val a⌋₊
  let d (g : A →+* ℝ) (a : A) := (m : ℝ) * g a - (n a : ℝ)
  have round (a : A) : 0 ≤ d f.val a ∧ d f.val a < 1 := by
    unfold d n
    exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (f.nonneg ha a))),
      sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  let x : A := ((F.card : A) + 1) + ∑ a ∈ F, 2 * ((m : A) * a) * (n a : A)
  let y : A := ∑ a ∈ F, (((m : A) * a)^2 + (n a : A)^2)
  have formula (g : A →+* ℝ) :
      g y - g x = (∑ a ∈ F, (d g a)^2) - ((F.card : ℝ) + 1) := by
    simp only [x,y,map_add,map_sum,map_mul,map_pow,map_natCast,map_one,map_ofNat]
    rw [add_comm ((F.card : ℝ) + 1),← sub_sub,← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    unfold d
    ring
  refine ⟨x,y,?_,?_⟩
  · have small : (∑ a ∈ F, (d f.val a)^2) ≤ (F.card : ℝ) := by
      calc
        _ ≤ ∑ _a ∈ F, (1 : ℝ) := by
          refine sum_le_sum fun a _ => ?_
          have ⟨lo,hi⟩ := round a
          nlinarith
        _ = _ := by simp
    linarith [formula f.val]
  · rintro g ⟨a,mem,far⟩
    have gap : (F.card : ℝ) + 1 < (d g a)^2 := by
      have ⟨lo,hi⟩ := round a
      unfold d at lo hi ⊢
      rcases lt_abs.mp far with h|h
      · have pos := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
        nlinarith [sq_nonneg ((m : ℝ) * g a - (n a : ℝ) - 1)]
      · have neg := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
        nlinarith [sq_nonneg ((m : ℝ) * g a - (n a : ℝ) + 1)]
    have le : (d g a)^2 ≤ ∑ b ∈ F, (d g b)^2 :=
      single_le_sum (fun b _ => sq_nonneg (d g b)) mem
    linarith [formula g]

#print axioms polynomial_separate
end ATG.Strassen
