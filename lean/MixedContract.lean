import SmallIntegral

/-! A ternary contraction preserves the high error exponent. Its low
error accumulates at most once per input key. For integer output the
strict bound N < 2^q forces the low error to vanish. -/
namespace ATG.Slices
open ATG.ModOrder Finset

theorem integer_gap {q N : ℕ} (tiny : N < 2^q)
    {g l : ℚ} (high : High q g) (low : |l| ≤ (N : ℚ) / 2^q)
    (k : ℤ) (eq : (k : ℚ) = g + l) (bound : |k| ≤ (N : ℤ)) : k = 0 := by
  obtain ⟨z,rfl⟩ := high
  have lt : |l| < 1 := low.trans_lt ((div_lt_one (by positivity)).mpr (by exact_mod_cast tiny))
  have small : |k - 2^q * z| < (1 : ℤ) := by
    have le : |(k : ℚ) - 2^q * (z : ℚ)| < 1 := by
      rw [eq,add_sub_cancel_left]
      exact lt
    exact_mod_cast le
  have mult : k = 2^q * z := by
    obtain ⟨_,_⟩ := abs_lt.mp small
    omega
  by_cases hz : z = 0
  · simp [mult,hz]
  have one : 1 ≤ |z| := (show 0 < |z| from abs_pos.mpr hz)
  have big : (2 : ℤ)^q ≤ |k| := by
    rw [mult,abs_mul,abs_of_pos (by positivity : (0 : ℤ) < 2^q)]
    exact le_mul_of_one_le_right (by positivity) one
  exact False.elim ((not_le_of_gt (show (N : ℤ) < 2^q by exact_mod_cast tiny))
    (big.trans bound))

/-- At N = 2^q the scalar gap argument fails even with both errors
nonzero. The integer 2^q - 1 is the sum of a high term and -1.
This concerns the contracted scalar test alone. -/
theorem integer_gap_boundary {q : ℕ} (hq : 0 < q) :
    ∃ (k : ℤ) (g l : ℚ), 0 < k ∧ |k| ≤ (2:ℤ)^q ∧
      High q g ∧ g ≠ 0 ∧ |l| ≤ ((2^q : ℕ) : ℚ) / 2^q ∧ l ≠ 0 ∧
      (k : ℚ) = g + l := by
  have pos : 1 < (2 : ℤ)^q := one_lt_pow₀ (by decide) hq.ne'
  refine ⟨2^q - 1, 2^q, -1, by omega, ?_, ⟨1,by simp⟩, by positivity,
    ?_, by norm_num, ?_⟩
  · rw [abs_of_pos (by omega)]
    omega
  · push_cast
    rw [div_self (by positivity)]
    norm_num
  · push_cast
    ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
  {X Y : Tensor A} {q : ℕ}

theorem contract_errors (acc : Accuracy q X Y)
    (v : ∀ i, A i → ℤ) (small : ∀ i, Ternary (v i)) :
    ∃ g l : ℚ, High q g ∧ |l| ≤ (Fintype.card (Key A) : ℚ) / 2^q ∧
      intContract X v = intContract Y v + g + l := by
  choose g l hg hl eq using acc
  let w (x : Key A) := ∏ i, (v i (x i) : ℚ)
  have hw (x : Key A) : Height 0 (w x) := by
    simpa only [mul_zero] using Height.prod fun i => (small i).height (x i)
  refine ⟨∑ x, w x * g x,∑ x, w x * l x,High.sum ?_,?_,?_⟩
  · intro x
    exact High.scale (a := 0) (by simpa using hg x) (hw x)
  · calc
      _ ≤ ∑ x, |w x * l x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Key A, ((2 : ℚ)^q)⁻¹ := sum_le_sum fun x _ =>
        Low.scale (a := 0) (b := q) (by simpa using hl x) (hw x)
      _ = _ := by simp [div_eq_mul_inv]
  · simp only [intContract,contract,eq,mul_add,sum_add_distrib,w]

theorem contract_obstruction (acc : Accuracy q X Y)
    (tiny : Fintype.card (Key A) < 2^q)
    (v : ∀ i, A i → ℤ) (small : ∀ i, Ternary (v i)) (zero : intContract Y v = 0)
    (k : ℤ) (eq : intContract X v = k) (bound : |k| ≤ (Fintype.card (Key A) : ℤ)) :
    k = 0 := by
  obtain ⟨g,l,high,low,split⟩ := contract_errors acc v small
  rw [zero,zero_add,eq] at split
  exact integer_gap tiny high low k split bound

#print axioms integer_gap
#print axioms integer_gap_boundary
#print axioms contract_errors
#print axioms contract_obstruction
end ATG.Slices
