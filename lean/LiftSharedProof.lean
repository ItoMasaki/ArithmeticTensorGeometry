import LiftSharedSpectrum
import LiftRates
import LiftMatrixNoise
import Mathlib.Analysis.Complex.Basic

/-! A label shared by all sites. One matrix cut separates a distinguished
site from all others, which read the same word. The resulting restriction
is square even when the full flattening is very rectangular. -/
namespace ATG.Lift.Shared
open ATG.Precision ATG.ModOrder Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- The accurate diagonal forces a large rank, while the strict spectral
test at that same size bounds this rank from above. -/
theorem witness {K : Type} [RCLike K] (i₀ : ι) {t x : Unit → ℕ} {n h D : ℕ} {lattice : Bool}
    (Z : Data K (Axis (target (sites ι) t).axis n)) (hd : 2 ≤ D) (hn : 4 ≤ n)
    (strict : (spectrumOver K i₀).eval () _ Z < (spectrumOver K i₀).eval () _ (castData K (supply (sites ι) x 0)) ^ n)
    (err : ∀ z, Noise lattice D h ((t ()+2) * n)
      (power (target (sites ι) t).entries n z) (Z z)) :
    ∃ s : ℕ, (2^t ())^n ≤ 4*(2 + (if lattice then h else 0))*s ∧ s < (2^x ())^n := by
  let M := Matrix.of (fun u v : Fin n → Fin (2^t ()) =>
    Z (fun i => if i = i₀ then read t n i u else read t n i v))
  have ub : M.rank < (2^x ())^n := by
    rw [sum_eval_over] at strict
    have limit : (M.rank : ℝ) < ((2:ℝ)^x ())^n := (read_rank_over K i₀ t n Z).trans_lt strict
    exact_mod_cast limit
  refine ⟨M.rank, ?_, ub⟩
  have tiny : 4 * Fintype.card (Fin n → Fin (2^t ())) ≤ 2^((t ()+2)*n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
      show 4 = 2 ^ 2 by rfl, ← pow_add, add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have noise (i j) : Noise lattice D h ((t ()+2)*n) (if i=j then 1 else 0) (M i j) := by
    rw [← entry i₀ t n i j]
    exact err _
  have lower : Fintype.card (Fin n → Fin (2^t ())) ≤
      4*(2 + (if lattice then h else 0))*M.rank := by
    cases lattice
    · exact clean_over tiny M noise
    · exact noisy_over hd (Nat.mul_pos (by omega) (by omega))
        (tiny.trans (Nat.pow_le_pow_left hd _)) M noise
  simpa only [Fintype.card_fun, Fintype.card_fin] using lower

/-- A single sufficiently accurate size with a strict spectral comparison
already forces enough room for the diagonal in the augmented supply. -/
theorem fits_of_noise {K : Type} [RCLike K] (i₀ : ι) {t x : Unit → ℕ} {k n h D : ℕ} {lattice : Bool}
    (Z : Data K (Axis (target (sites ι) t).axis n)) (hd : 2 ≤ D) (hn : 4 ≤ n)
    (cost : 2 + (if lattice then h else 0) ≤ 2^(k*n+1))
    (strict : (spectrumOver K i₀).eval () _ Z < (spectrumOver K i₀).eval () _ (castData K (supply (sites ι) x 0)) ^ n)
    (err : ∀ z, Noise lattice D h ((t ()+2) * n)
      (power (target (sites ι) t).entries n z) (Z z)) :
    t () ≤ x () + k := by
  obtain ⟨_,lb,ub⟩ := witness i₀ Z hd hn strict err
  exact pair_size hn cost lb ub

theorem diagonal_over (K : Type) [RCLike K] (i₀ : ι) (lattice : Bool) (D : ℕ) (hd : 2 ≤ D) :
    DiagonalLift (spectrumOver K i₀) lattice D := by
  intro t x k b h Z grow _ sel tests err
  have cost : ∀ᶠ m in atTop, 2 + (if lattice then h m else 0) ≤ 2^(k*b m+1) := by
    cases lattice
    · exact Eventually.of_forall fun m => by
        change 2+0 ≤ 2^(k*b m+1)
        simpa only [pow_one, add_zero] using
          Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k*b m+1 by omega)
    · exact (sel rfl).mono fun _ hm => bits_bound hm
  obtain ⟨m,hn,hc,ht,he⟩ := ((grow.eventually_ge_atTop 4).and
    (cost.and (tests.and (err (t ()+2))))).exists
  exact fits (fits_of_noise i₀ (Z m) hd hn hc (ht ()) he)

theorem diagonal (i₀ : ι) (lattice : Bool) (D : ℕ) (hd : 2 ≤ D) :
    DiagonalLift (spectrumOver ℝ i₀) lattice D := diagonal_over ℝ i₀ lattice D hd

theorem diagonal_complex (i₀ : ι) (lattice : Bool) (D : ℕ) (hd : 2 ≤ D) :
    DiagonalLift (spectrumOver ℂ i₀) lattice D := diagonal_over ℂ i₀ lattice D hd

/-- A test family containing this cut inherits the theorem. Strict
comparison at every point supplies the single rank test used here. -/
theorem diagonal_of_cut {K : Type} [RCLike K] (i₀ : ι)
    {O : Spectrum (sites ι) K} (f : O.Point)
    (cut : ∀ (A : ι → Type) [∀ i, Fintype (A i)] (Z : Data K A),
      O.eval f A Z = (spectrumOver K i₀).eval () A Z)
    (lattice : Bool) (D : ℕ) (hd : 2 ≤ D) :
    DiagonalLift O lattice D := by
  intro t x k b h Z grow ord sel tests err
  refine diagonal_over K i₀ lattice D hd t x k b h Z grow ord sel ?_ err
  filter_upwards [tests] with m hm
  intro g
  change Unit at g
  cases g
  rw [← cut, ← cut]
  exact hm f

private theorem selector_room {h n k : ℕ} (hn : 4 ≤ n)
    (cost : bits (2+h) ≤ (k+(1/2:ℝ))*n) :
    4 * (2+h) ≤ 2^(k*n) * 2^n := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow,
      Nat.cast_mul, Nat.cast_ofNat]
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have len : (4:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right len h2.le, (div_le_iff₀ h2).mp cost]

/-- The limsup selector threshold is sufficient even at equality. The
epsilon form avoids any assumption that the normalized charges converge. -/
theorem diagonal_boundary {K : Type} [RCLike K] (i₀ : ι) (D : ℕ) (hd : 2 ≤ D)
    (t x : Unit → ℕ) (k : ℕ) (b h : ℕ → ℕ)
    (Z : ∀ m, Data K (Axis (target (sites ι) t).axis (b m)))
    (grow : Tendsto b atTop atTop)
    (sel : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, bits (2+h m) ≤ (k+ε)*b m)
    (tests : ∀ᶠ m in atTop, (spectrumOver K i₀).eval () _ (Z m) <
      (spectrumOver K i₀).eval () _ (castData K (supply (sites ι) x 0)) ^ b m)
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise true D (h m) (q * b m)
      (power (target (sites ι) t).entries (b m) u) (Z m u)) :
    target (sites ι) t ≤ supply (sites ι) x k := by
  obtain ⟨m,hn,hc,ht,he⟩ := ((grow.eventually_ge_atTop 4).and
    ((sel (1/2) (by norm_num)).and (tests.and (err (t ()+2))))).exists
  obtain ⟨s,lb,ub⟩ := witness i₀ (Z m) hd hn ht he
  apply fits
  by_contra! bad
  apply (not_lt_of_ge lb)
  calc
    _ < 4*(2+h m)*(2^x ())^(b m) := Nat.mul_lt_mul_of_pos_left ub (by positivity)
    _ ≤ 2^(k*b m)*2^(b m)*(2^x ())^(b m) := Nat.mul_le_mul_right _ (selector_room hn hc)
    _ = (2^(x ()+k+1))^(b m) := by
      rw [pow_add, pow_add, mul_pow, mul_pow, pow_mul, pow_one]
      ring
    _ ≤ (2^t ())^(b m) := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) bad) _

#print axioms witness
#print axioms fits_of_noise
#print axioms diagonal_of_cut
#print axioms diagonal_over
#print axioms diagonal
#print axioms diagonal_complex
#print axioms diagonal_boundary
end ATG.Lift.Shared
