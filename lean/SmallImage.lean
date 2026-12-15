import ModHeight

/-! Count binary subset sums after clearing all dyadic denominators.
Replacing a negative coefficient by its magnitude at the omitted
positions shifts every subset sum by the same constant. -/
namespace ATG.Slices
open ATG.ModOrder Finset

private def digit (z : ℤ) (b : Bool) : ℕ := if b then z.toNat else (-z).toNat

private theorem digit_diff (z : ℤ) (u v : Bool) :
    ((if u then 1 else 0) - (if v then 1 else 0) : ℤ) * z =
      (digit z u : ℤ) - digit z v := by
  cases u <;> cases v <;> simp [digit]
  omega

private theorem digit_le {q : ℚ} {z : ℤ} {h : ℕ} (hq : Height h q)
    (hz : q * 2^h = z) (b : Bool) : digit z b ≤ 2^(2*h) := by
  have scaled : |(z : ℚ)| ≤ 2^(2*h) := by
    rw [← hz,abs_mul,abs_of_nonneg (by positivity : (0 : ℚ) ≤ 2^h),two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right hq.1 (by positivity)
  have bound : |z| ≤ (↑(2^(2*h) : ℕ) : ℤ) := by exact_mod_cast scaled
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  unfold digit
  split <;> omega

/-- A row of height h has at most D · 2^(2h) + 1 distinct binary
subset sums. Collisions annihilate every row simultaneously. -/
theorem binary_code {D J : Type} [Fintype D] (f : J → D → ℚ) (h : ℕ)
    (hf : ∀ j a, Height h (f j a)) :
    ∃ code : (D → Bool) → J → Fin (Fintype.card D * 2^(2*h) + 1),
      ∀ u v, code u = code v → ∀ j,
        (∑ a, ((if u a then 1 else 0) - (if v a then 1 else 0) : ℤ) * f j a) = 0 := by
  choose z hz using fun j a => (hf j a).2
  have bound (u : D → Bool) (j : J) :
      (∑ a, digit (z j a) (u a)) ≤ Fintype.card D * 2^(2*h) := by
    calc
      _ ≤ ∑ _ : D, 2^(2*h) := sum_le_sum fun a _ => digit_le (hf j a) (hz j a) _
      _ = _ := by simp
  refine ⟨fun u j => ⟨_,Nat.lt_succ_of_le (bound u j)⟩,?_⟩
  intro u v eq j
  have he : (∑ a, digit (z j a) (u a)) = ∑ a, digit (z j a) (v a) :=
    congrArg Fin.val (congrFun eq j)
  have vanish : (∑ a, ((if u a then 1 else 0) - (if v a then 1 else 0) : ℤ) * z j a) = 0 := by
    simp only [digit_diff,sum_sub_distrib,← Nat.cast_sum,he,sub_self]
  apply mul_right_cancel₀ (by positivity : (2 : ℚ)^h ≠ 0)
  rw [sum_mul,zero_mul]
  simp only [mul_assoc,hz]
  exact_mod_cast vanish

#print axioms binary_code
end ATG.Slices
