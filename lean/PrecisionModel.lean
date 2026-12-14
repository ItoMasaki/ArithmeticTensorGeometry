import PrecisionLabels
import PrecisionSupply

/-! The two evaluations used in the high-precision argument.
All equations are hypotheses about the concrete label and supply tensors.
Only the displayed consequences of the two spectral theories are needed. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Nonempty I] [NormedField K] [CharZero K]

def sumPrice (width : I → ℝ) (x : I → ℕ) (a : ℝ) : ℝ :=
  if a = 0 then univ.sup' univ_nonempty (fun i => (x i : ℝ) * width i)
  else a * (Real.log (∑ j, (2:ℝ) ^ ((x j : ℝ) * width j / a)) / Real.log 2)

/-- The modular evaluation, including its zero-scale case. -/
structure Flat (S : I → Finset ι) (width : I → ℝ) (delta : ℝ) where
  H : Based ι → ℝ
  mono : Monotone H
  scale : ℝ
  nonneg : 0 ≤ scale
  on_target : ∀ t, H (target S t) = ∑ i, (t i : ℝ) * width i
  on_supply : ∀ x k, H (supply S x k) = sumPrice width x scale + k * delta

variable {S : I → Finset ι} {width : I → ℝ} {delta : ℝ}

theorem Flat.compare (M : Flat S width delta) {t x : I → ℕ} {k : ℕ}
    (rel : target S t ≤ supply S x k) :
    ∃ i, ∑ j, (t j : ℝ) * width j ≤
      (x i : ℝ) * width i + M.scale * bits (Fintype.card I) + k * delta := by
  have bound := M.mono rel
  rw [M.on_target, M.on_supply, sumPrice] at bound
  rcases M.nonneg.eq_or_lt with h | h
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j => (x j : ℝ)*width j)
    refine ⟨i, ?_⟩
    simpa only [← h, if_true, hi, zero_mul, add_zero] using bound
  · rw [if_neg h.ne'] at bound
    obtain ⟨i, hi⟩ := supply_cost width x M.scale h
    exact ⟨i, bound.trans (add_le_add_right hi _)⟩

abbrev Data (K : Type) (A : ι → Type) := Key A → K

def castData (K : Type) [NormedField K] [CharZero K] (U : Based ι) : Data K U.axis :=
  fun u => (U.entries u : K)

/-- A family of ordinary tests. A point can maximize on any of the
specified supports. Restriction here only uses coordinate selection. -/
structure Spectrum (S : I → Finset ι) (K : Type) [NormedField K] [CharZero K] where
  Point : Type*
  eval : Point → (A : ι → Type) → [∀ i, Fintype (A i)] → Data K A → ℝ
  select : ∀ f (A B : ι → Type) [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
      (e : (i : ι) → A i → B i) (Y : Data K B),
      eval f A (fun u => Y (fun i => e i (u i))) ≤ eval f B Y
  value : Point → I → ℝ
  on_bit : ∀ f i, value f i =
    eval f _ (castData K (target S (fun j => if j = i then 1 else 0)))
  one_le : ∀ f i, 1 ≤ value f i
  nontrivial : ∀ f, ∃ i, 1 < value f i
  on_sum : ∀ f x, eval f _ (castData K (supply S x 0)) = ∑ i, value f i ^ x i

/-- The zero tensor is allowed. Its value is compared before taking logs. -/
def SpectralBound (O : Spectrum S K) (width : I → ℝ) {A : ι → Type}
    [∀ i, Fintype (A i)] (Y : Data K A) (c : ℝ) : Prop :=
  ∀ f, O.eval f A Y ≤ 0 ∨ Real.log (O.eval f A Y) / Real.log 2 ≤ c * ratio width (O.value f)

omit [Fintype ι] in
theorem Spectrum.strict (O : Spectrum S K) {A B : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] {Y : Data K B} {c s : ℝ}
    {n : ℕ} {x : I → ℕ} (hw : ∀ i, 0 < width i)
    (bound : SpectralBound O width Y c) (hc : c < n * s)
    (hx : ∀ i, s ≤ (x i : ℝ) * width i) (e : (i : ι) → A i → B i) (f : O.Point) :
    O.eval f A (fun u => Y (fun i => e i (u i))) <
      O.eval f _ (castData K (supply S x 0)) ^ n := by
  refine lt_of_le_of_lt (O.select f A B e Y) ?_
  rw [O.on_sum]
  have pos : 0 < ∑ i, O.value f i ^ x i := sum_pos
    (fun i _ => pow_pos (zero_lt_one.trans_le (O.one_le f i)) _) univ_nonempty
  rcases le_or_gt (O.eval f B Y) 0 with h | h
  · exact h.trans_lt (pow_pos pos _)
  apply (Real.log_lt_log_iff h (pow_pos pos _)).mp
  rw [Real.log_pow]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_lt_div_iff_of_pos_right hp).mp
  have h₁ := (bound f).resolve_left (not_le.mpr h)
  have h₂ := mul_lt_mul_of_pos_right hc (ratio_pos width (O.value f) hw (O.nontrivial f))
  have h₃ := direct_sum_readout width (O.value f) s 1 x hw (O.one_le f) (by simpa using hx)
  simp only [Nat.cast_one, mul_one] at h₃
  rw [mul_assoc] at h₂
  rw [mul_div_assoc]
  exact h₁.trans_lt (h₂.trans_le (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg n)))

#print axioms Flat.compare
#print axioms Spectrum.strict
end ATG.Precision
