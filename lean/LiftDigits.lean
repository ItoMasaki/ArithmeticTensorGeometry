import LiftAssembly
import LiftOrdinary

/-! Interface for the remaining arithmetic construction. The hypothesis
concerns a single accurate block, with no spectral or limiting premise.
Assembly, selector costs, and the subsequence argument are separate proofs. -/
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Filter

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [DecidableEq I] [Nonempty I] [RCLike K]
    {S : I → Finset ι} {D : ℕ} {O : Spectrum S K}

/-- The digit expansion still to be constructed in the unrestricted
mixed case. At a fixed block length the height rate L may depend on
the input, but the cutoff parameters and accuracy rate cannot. -/
def DigitConstruction (K : Type) [RCLike K] (S : I → Finset ι) (D : ℕ) : Prop :=
  ∀ (t x : I → ℕ) (k r c : ℕ), 0 < r → 0 < c → ∃ j M Q n₀ : ℕ,
    ∀ (n h : ℕ), n₀ ≤ n →
    ∀ Z : Data K (Axis (target S t).axis n),
      ConstantCopies (power (supply S x 0).entries n) Z →
      (∀ u, Noise true D h (Q*n) (power (target S t).entries n u) (Z u)) →
      ∃ L : ℕ, ∀ᶠ b : ℕ in atTop, Expansion K (target S t).entries S x n b j h M k r c L

/-- The limsup selector condition includes equality and k = 0. -/
theorem grid_boundary_of_digits (sc : SpectralComparison O) (gen : DigitConstruction K S D)
    (t x : I → ℕ) (k : ℕ) (b h : ℕ → ℕ)
    (Z : ∀ m, Data K (Axis (target S t).axis (b m)))
    (grow : Tendsto b atTop atTop)
    (sel : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, bits (2+h m) ≤ (k+ε)*b m)
    (tests : ∀ᶠ m in atTop, ∀ f, O.eval f _ (Z m) <
      O.eval f _ (castData K (supply S x 0)) ^ b m)
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise true D (h m) (q*b m)
      (power (target S t).entries (b m) u) (Z m u)) :
    target S t ≤ supply S x k := by
  apply from_expansions (K := K) (target S t).dyadic
  intro r c hr hc
  obtain ⟨j,M,Q,n₀,build⟩ := gen t x k r c hr hc
  refine ⟨j,M,fun ε he N => ?_⟩
  obtain ⟨m,large,fit,strict,noise⟩ := ((grow.eventually_ge_atTop (max N n₀)).and
    ((sel ε he).and (tests.and (err Q)))).exists
  obtain ⟨hN,h₀⟩ := max_le_iff.mp large
  obtain ⟨L,plans⟩ := build (b m) (h m) h₀ (Z m) (sc.copies (t := t) (x := x) strict) noise
  exact ⟨b m,h m,L,hN,fit,plans⟩

theorem grid_lift_of_digits (sc : SpectralComparison O) (gen : DigitConstruction K S D) :
    DiagonalLift O true D := by
  intro t x k b h Z grow _ sel tests err
  refine grid_boundary_of_digits sc gen t x k b h Z grow ?_ tests err
  intro ε he
  filter_upwards [sel rfl] with m hm
  rw [mul_comm] at hm
  exact hm.le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (by positivity))

#print axioms grid_boundary_of_digits
#print axioms grid_lift_of_digits
end ATG.Lift
