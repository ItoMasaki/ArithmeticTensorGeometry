import LiftFullSpectrum
import LiftFullRates
import LiftMatrixNoise
import Mathlib.Analysis.Complex.Basic

/-! Full-support labels of arbitrary finite multiplicity. The target
alphabet is a product and the source alphabet is a disjoint union.
A single-site cut reads all target letters simultaneously. -/
namespace ATG.Lift.Full
open ATG.Precision ATG.ModOrder Filter Finset

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Fintype I] [DecidableEq I] [Nonempty I] [RCLike K]

/-- The direct sum can have a size which is not a power of two. Retain
the power inequality until the asymptotic comparison. -/
theorem witness (i₀ : ι) {t x : I → ℕ} {n h D : ℕ} {lattice : Bool}
    (Z : Data K (Axis (target (sites ι I) t).axis n)) (hd : 2 ≤ D) (hn : 1 ≤ n)
    (strict : (spectrumOver K I i₀).eval () _ Z <
      (spectrumOver K I i₀).eval () _ (castData K (supply (sites ι I) x 0)) ^ n)
    (err : ∀ z, Noise lattice D h (((∑ i, t i)+2) * n)
      (power (target (sites ι I) t).entries n z) (Z z)) :
    (∏ i, 2^t i)^n ≤ 4*(2 + (if lattice then h else 0))*(∑ i, 2^x i)^n := by
  let W := Fin n → ((p : I) → Fin (2^t p))
  let M := Matrix.of (fun u v : W =>
    Z (fun i => if i = i₀ then read t n i u else read t n i v))
  have ub : M.rank < (∑ i, 2^x i)^n := by
    rw [sum_eval_over] at strict
    have limit : (M.rank : ℝ) < (∑ i, (2:ℝ)^x i)^n :=
      (read_rank_over K i₀ t n Z).trans_lt strict
    exact_mod_cast limit
  have count : Fintype.card W = (∏ i, 2^t i)^n := by
    unfold W
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_pi]
    simp only [Fintype.card_fin]
  have tiny : 4 * Fintype.card W ≤ 2^(((∑ i, t i)+2)*n) := by
    rw [count, prod_pow_eq_pow_sum, ← pow_mul, show 4 = 2^2 by rfl, ← pow_add, add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have noise (i j : W) : Noise lattice D h (((∑ i, t i)+2)*n)
      (if i=j then 1 else 0) (M i j) := by
    rw [← entry i₀ t n i j]
    exact err _
  refine le_trans ?_ (Nat.mul_le_mul_left _ ub.le)
  rw [← count]
  cases lattice
  · exact clean_over tiny M noise
  · exact noisy_over hd (Nat.mul_pos (by omega) hn)
      (tiny.trans (Nat.pow_le_pow_left hd _)) M noise

/-- The non-strict upper limit for the logarithmic denominator is
sufficient. A constant factor is negligible even on the boundary. -/
theorem diagonal_boundary (i₀ : ι) {lattice : Bool} (D : ℕ) (hd : 2 ≤ D)
    (t x : I → ℕ) (k : ℕ) (b h : ℕ → ℕ)
    (Z : ∀ m, Data K (Axis (target (sites ι I) t).axis (b m)))
    (grow : Tendsto b atTop atTop)
    (sel : lattice = true → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, bits (2+h m) ≤ (k+ε)*b m)
    (tests : ∀ᶠ m in atTop, (spectrumOver K I i₀).eval () _ (Z m) <
      (spectrumOver K I i₀).eval () _ (castData K (supply (sites ι I) x 0)) ^ b m)
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise lattice D (h m) (q * b m)
      (power (target (sites ι I) t).entries (b m) u) (Z m u)) :
    target (sites ι I) t ≤ supply (sites ι I) x k := by
  apply fits
  apply growth (h := fun m => if lattice then h m else 0) grow
  · intro ε he
    cases lattice
    · have lim : Tendsto (fun m => (b m : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp grow
      filter_upwards [lim.eventually_ge_atTop (bits (2+0) / (k+ε))] with m hm
      exact (div_le_iff₀' (by positivity : 0 < (k:ℝ)+ε)).mp hm
    · exact sel rfl ε he
  · filter_upwards [grow.eventually_ge_atTop 1, tests, err ((∑ i, t i)+2)] with m hn ht he
    exact witness i₀ (Z m) hd hn ht he

theorem diagonal_over (K I : Type) [RCLike K] [Fintype I] [DecidableEq I] [Nonempty I]
    (i₀ : ι) (lattice : Bool) (D : ℕ) (hd : 2 ≤ D) :
    DiagonalLift (spectrumOver K I i₀) lattice D := by
  intro t x k b h Z grow _ sel tests err
  refine diagonal_boundary i₀ D hd t x k b h Z grow ?_ (tests.mono fun _ hm => hm ()) err
  intro eq ε he
  filter_upwards [sel eq] with m hm
  apply hm.le.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (Nat.cast_nonneg _)

theorem diagonal (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (i₀ : ι)
    (lattice : Bool) (D : ℕ) (hd : 2 ≤ D) :
    DiagonalLift (spectrumOver ℝ I i₀) lattice D := diagonal_over ℝ I i₀ lattice D hd

theorem diagonal_complex (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (i₀ : ι)
    (lattice : Bool) (D : ℕ) (hd : 2 ≤ D) :
    DiagonalLift (spectrumOver ℂ I i₀) lattice D := diagonal_over ℂ I i₀ lattice D hd

/-- The same conclusion holds for any family containing the chosen cut. -/
theorem diagonal_of_cut (i₀ : ι) {O : Spectrum (sites ι I) K} (f : O.Point)
    (cut : ∀ (A : ι → Type) [∀ i, Fintype (A i)] (Z : Data K A),
      O.eval f A Z = (spectrumOver K I i₀).eval () A Z)
    (lattice : Bool) (D : ℕ) (hd : 2 ≤ D) :
    DiagonalLift O lattice D := by
  intro t x k b h Z grow ord sel tests err
  refine diagonal_over K I i₀ lattice D hd t x k b h Z grow ord sel ?_ err
  filter_upwards [tests] with m hm
  intro g
  change Unit at g
  cases g
  rw [← cut, ← cut]
  exact hm f

#print axioms witness
#print axioms diagonal_boundary
#print axioms diagonal_over
#print axioms diagonal
#print axioms diagonal_complex
#print axioms diagonal_of_cut
end ATG.Lift.Full
