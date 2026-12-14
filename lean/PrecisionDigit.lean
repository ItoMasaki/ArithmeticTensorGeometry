import PrecisionNoise

/-! Coordinate estimates for a signed radix exponent. The small-exponent
branch measures the whole noise product, whereas divisibility in the
large-exponent branch is tested after expanding the factors. -/
noncomputable section
namespace ATG.Precision
open Finset

variable {ι : Type} [Fintype ι] {D B C M h count : ℕ} {d : ℤ}
    {U : ℚ} {N : ι → ℚ}

/-- The estimate allows negative radix exponents and real precision rates.
B and C include the block length. -/
theorem digit_low {t : ℝ} (hd : 2 ≤ D) (hu : |U| ≤ (D : ℚ)^B)
    (hn : ∀ i, |(N i : ℝ)| ≤ (D : ℝ)^(-t))
    (budget : (d : ℝ) + B + C ≤ t * Fintype.card ι) :
    |(D : ℚ)^d * U * ∏ i, N i| ≤ ((D : ℚ)^C)⁻¹ := by
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have pos : (0 : ℝ) < D := lt_of_lt_of_le zero_lt_one hD
  have hU : |(U : ℝ)| ≤ (D : ℝ)^B := by exact_mod_cast hu
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_mul, Rat.cast_mul, Rat.cast_zpow,
    Rat.cast_natCast, Rat.cast_prod, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast,
    abs_mul, abs_mul, abs_prod, abs_of_pos (by positivity : 0 < (D : ℝ)^d)]
  have hp : (∏ i, |(N i : ℝ)|) ≤ ((D : ℝ)^(-t))^Fintype.card ι := by
    rw [← card_univ, ← prod_const]
    exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hn i
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hU (by positivity)) hp
    (by positivity) (by positivity)).trans
  rw [← Real.rpow_intCast, ← Real.rpow_natCast (D : ℝ) B,
    ← Real.rpow_natCast (D : ℝ) C, ← Real.rpow_mul_natCast pos.le,
    ← Real.rpow_add pos, ← Real.rpow_add pos, ← Real.rpow_neg pos.le]
  exact Real.rpow_le_rpow_of_exponent_le hD (by linarith)

/-- Only the positions in s spend denominator bits. No magnitude bound on
the factors is needed to preserve a radix multiple. -/
theorem digit_high (s : Finset ι) (hs : s.card ≤ count)
    (hu : ∃ u : ℤ, U = u) (hn : ∀ i ∈ s, ∃ z : ℤ, (D : ℚ)^h * N i = z)
    (hz : ∀ i ∉ s, ∃ z : ℤ, N i = z) (budget : ((M + h * count : ℕ) : ℤ) ≤ d) :
    ∃ z : ℤ, (D : ℚ)^d * U * ∏ i, N i = (D : ℚ)^M * z := by
  classical
  obtain ⟨u, rfl⟩ := hu
  let e : ι → ℕ := fun i => if i ∈ s then h else 0
  have hv : ∀ i, ∃ z : ℤ, (D : ℚ)^(e i) * N i = z := by
    intro i
    by_cases hi : i ∈ s
    · simpa [e, hi] using hn i hi
    · simpa [e, hi] using hz i hi
  choose z hZ using hv
  have total : ∑ i, e i = h * s.card := by
    unfold e
    rw [sum_ite_mem]
    simp [Nat.mul_comm]
  have hp : (D : ℚ)^(h * s.card) * ∏ i, N i = ↑(∏ i, z i) := by
    rw [← total, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, Int.cast_prod]
    exact prod_congr rfl fun i _ => hZ i
  have hle := Nat.mul_le_mul_left h hs
  let k := (d - ↑(M + h * s.card)).toNat
  have he : d = ((M + h * s.card + k : ℕ) : ℤ) := by unfold k; omega
  refine ⟨(D : ℤ)^k * u * ∏ i, z i, ?_⟩
  rw [he, zpow_natCast, pow_add, pow_add, Int.cast_mul, Int.cast_mul, ← hp]
  push_cast
  ring

/-- Expanding Z − A, every word with fewer than r occurrences of A can
be absorbed in a single radix multiple. The remaining sum is explicit. -/
theorem digit_split [DecidableEq ι] {r : ℕ} (Z : ι → ℤ) (A : ι → ℚ)
    (hu : ∃ u : ℤ, U = u) (ha : ∀ i, ∃ v : ℤ, (D : ℚ)^h * A i = v)
    (budget : ((M + h * (r-1) : ℕ) : ℤ) ≤ d) :
    ∃ z : ℤ, (D : ℚ)^d * U * ∏ i, ((Z i : ℚ) - A i) = (D : ℚ)^M * z +
      ∑ s : Finset ι with r ≤ s.card, (D : ℚ)^d * U *
        ((∏ i ∈ s, -A i) * ∏ i ∈ sᶜ, (Z i : ℚ)) := by
  let word (s : Finset ι) := (D : ℚ)^d * U *
    ((∏ i ∈ s, -A i) * ∏ i ∈ sᶜ, (Z i : ℚ))
  have small (s : Finset ι) (hs : ¬r ≤ s.card) : ∃ z : ℤ, word s = (D : ℚ)^M * z := by
    let f : ι → ℚ := fun i => if i ∈ s then -A i else Z i
    have he : (∏ i ∈ s, -A i) * (∏ i ∈ sᶜ, (Z i : ℚ)) = ∏ i, f i := by
      rw [← prod_mul_prod_compl s f]
      congr 1
      · exact prod_congr rfl fun i hi => by simp [f, hi]
      · exact prod_congr rfl fun i hi => by simp [f, mem_compl.mp hi]
    unfold word
    rw [he]
    apply digit_high s (by omega : s.card ≤ r-1) hu _ _ budget
    · intro i hi
      obtain ⟨v, hv⟩ := ha i
      exact ⟨-v, by simp [f, hi, hv]⟩
    · exact fun i hi => ⟨Z i, by simp [f, hi]⟩
  choose! z hz using small
  refine ⟨∑ s : Finset ι with ¬r ≤ s.card, z s, ?_⟩
  have expand : (∏ i, ((Z i : ℚ) - A i)) =
      ∏ i, (-A i + (Z i : ℚ)) := by simp [sub_eq_add_neg, add_comm]
  rw [expand, Fintype.prod_add, mul_sum, Int.cast_sum, mul_sum]
  rw [← sum_filter_add_sum_filter_not univ (fun s : Finset ι => r ≤ s.card) word, add_comm]
  congr 1
  exact sum_congr rfl fun s hs => hz s (mem_filter.mp hs).2

#print axioms digit_split
#print axioms digit_low
#print axioms digit_high
end ATG.Precision
