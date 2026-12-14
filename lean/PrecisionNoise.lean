import ModOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Ordinary and arithmetic entrywise errors. The low arithmetic term
has a fixed denominator budget h. Reducing the requested precision changes
only the high integer witness, leaving the low term and its witness intact. -/
noncomputable section
namespace ATG.Precision
open Filter

def Noise {K : Type} [NormedField K] [CharZero K]
    (lattice : Bool) (D h q : ℕ) (y : ℚ) (a : K) : Prop :=
  if lattice then
    ∃ z : ℤ, ∃ l : K, (y : K) = a + (D : K)^q * z + l ∧
      ‖l‖ ≤ ((D : ℝ)^q)⁻¹ ∧ ∃ w : ℤ, (D : K)^h * l = w
  else ‖(y : K) - a‖ ≤ ((2 : ℝ)^q)⁻¹

/-- The real exponent t includes the block length. Only the integer
divisibility exponent is rounded up. -/
def RatedNoise {K : Type} [NormedField K] [CharZero K]
    (lattice : Bool) (D h : ℕ) (t : ℝ) (y : ℚ) (a : K) : Prop :=
  if lattice then
    ∃ z : ℤ, ∃ l : K, (y : K) = a + (D : K)^⌈t⌉₊ * z + l ∧
      ‖l‖ ≤ (D : ℝ)^(-t) ∧ ∃ w : ℤ, (D : K)^h * l = w
  else ‖(y : K) - a‖ ≤ (2 : ℝ)^(-t)

variable {K : Type} [NormedField K] [CharZero K]
variable {lattice : Bool} {D h p q : ℕ} {y : ℚ} {a : K} {t : ℝ}

private theorem weaken {d : ℝ} (hd : 1 ≤ d) (hp : (p : ℝ) ≤ t) :
    d^(-t) ≤ (d^p)⁻¹ := by
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  rw [Real.rpow_neg hd'.le, ← Real.rpow_natCast]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hd hp)

theorem RatedNoise.toNoise (ha : RatedNoise lattice D h t y a)
    (hd : 2 ≤ D) (hp : (p : ℝ) ≤ t) : Noise lattice D h p y a := by
  cases lattice
  · exact le_trans ha (weaken (by norm_num) hp)
  · obtain ⟨z, l, he, hl, hw⟩ := ha
    have hq : p ≤ ⌈t⌉₊ := Nat.cast_le.mp (hp.trans (Nat.le_ceil t))
    have hD : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    refine ⟨(D : ℤ)^(⌈t⌉₊ - p) * z, l, ?_, hl.trans (weaken hD hp), hw⟩
    push_cast
    rw [he, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hq]

theorem Noise.mono (ha : Noise lattice D h q y a) (hd : 2 ≤ D) (hp : p ≤ q) :
    Noise lattice D h p y a := by
  apply RatedNoise.toNoise (t := (q : ℝ)) _ hd (Nat.cast_le.mpr hp)
  simpa only [RatedNoise, Noise, Nat.ceil_natCast, Real.rpow_neg (Nat.cast_nonneg D),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast] using ha

/-- The cutoff in n is uniform in the entries i, even when their number grows. -/
theorem RatedNoise.eventually_noise {I : ℕ → Type} {N H : ℕ → ℕ} {rate : ℕ → ℝ}
    {Y : ∀ n, I n → ℚ} {A : ∀ n, I n → K}
    (hd : 2 ≤ D) (grow : Tendsto rate atTop atTop)
    (ha : ∀ᶠ n in atTop, ∀ i, RatedNoise lattice D (H n) (rate n * N n) (Y n i) (A n i))
    (c : ℕ) : ∀ᶠ n in atTop, ∀ i, Noise lattice D (H n) (c * N n) (Y n i) (A n i) := by
  filter_upwards [ha, grow.eventually_ge_atTop (c : ℝ)] with n hn hc
  intro i
  apply (hn i).toNoise hd
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

/-- A bound for every real exponential rate implies the ordinary binary
precision condition. The base and denominator parameters are irrelevant here. -/
theorem ordinary_eventually_noise {I : ℕ → Type} {N : ℕ → ℕ}
    {Y : ∀ n, I n → ℚ} {A : ∀ n, I n → K}
    (ha : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ i,
      ‖(Y n i : K) - A n i‖ ≤ Real.exp (-r * N n))
    (D : ℕ) (H : ℕ → ℕ) (c : ℕ) :
    ∀ᶠ n in atTop, ∀ i, Noise false D (H n) (c * N n) (Y n i) (A n i) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [ha (Real.log 2 * (c + 1)) (by positivity)] with n hn
  intro i
  unfold Noise
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply (hn i).trans
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp, Nat.cast_mul]
  linarith only [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) (N n))]

private theorem low_rat {l : ℚ} (hl : ‖l‖ ≤ ((2 : ℝ)^q)⁻¹) : ModOrder.Low q l := by
  unfold ModOrder.Low
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_inv, Rat.cast_pow]
  rw [← Rat.norm_cast_real, Real.norm_eq_abs] at hl
  simpa using hl

theorem Noise.close_ordinary {x : ℚ} (ha : Noise false D h q y x) :
    ModOrder.Close q y x := by
  have hl : ‖y - x‖ ≤ ((2 : ℝ)^q)⁻¹ := by simpa [Noise] using ha
  exact ⟨0, y - x, ModOrder.High.zero _, low_rat hl, by ring⟩

/-- For an even base the high term is a multiple of 2^q and the low bound
is at least as strong as the binary one. -/
theorem Noise.close {x : ℚ} (ha : Noise lattice D h q y x) (hd : 2 ≤ D)
    (he : 2 ∣ D) : ModOrder.Close q y x := by
  cases lattice
  · exact ha.close_ordinary
  · obtain ⟨z, l, hy, hl, _⟩ := ha
    refine ⟨(D : ℚ)^q * z, l, ?_, low_rat (hl.trans ?_), by simpa using hy⟩
    · obtain ⟨u, hu⟩ := he
      refine ⟨(u : ℤ)^q * z, ?_⟩
      rw [hu]
      push_cast
      rw [mul_pow, mul_assoc]
    · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _)

#print axioms RatedNoise.toNoise
#print axioms Noise.mono
#print axioms RatedNoise.eventually_noise
#print axioms ordinary_eventually_noise
#print axioms Noise.close_ordinary
#print axioms Noise.close

end ATG.Precision
