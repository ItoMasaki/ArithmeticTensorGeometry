import LiftRepeat
import LiftGrid
import LiftSelector

/-! From the strict, fixed-tensor comparison property of ordinary
spectral points to the ordinary diagonal lift. The property below is the
precise instance of spatial:prop:spectral that the proof needs. It makes
no precision, height, subsequence or modular comparison assumptions. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Filter

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    [RCLike K] {S : I → Finset ι} {O : Spectrum S K}

/-- Strict comparison for a single nonzero tensor against a fixed power
of the unaugmented direct sum. Only the target formats used here occur. -/
def SpectralComparison (O : Spectrum S K) : Prop :=
  ∀ (t x : I → ℕ) (n : ℕ) (Z : Data K (Axis (target S t).axis n)),
    Z ≠ 0 → (∀ f, O.eval f _ Z < O.eval f _ (castData K (supply S x 0)) ^ n) →
      ConstantCopies (power (supply S x 0).entries n) Z

omit [Fintype ι] in
private theorem bit_norm (S : I → Finset ι) (t : I → ℕ) (n : ℕ)
    (u : Key (Axis (target S t).axis n)) : ‖(power (target S t).entries n u : K)‖ ≤ 1 := by
  rcases target_power_bit S t n u with h|h <;> simp [h]

theorem SpectralComparison.copies (sc : SpectralComparison O) {t x : I → ℕ} {n : ℕ}
    {Z : Data K (Axis (target S t).axis n)}
    (strict : ∀ f, O.eval f _ Z < O.eval f _ (castData K (supply S x 0)) ^ n) :
    ConstantCopies (power (supply S x 0).entries n) Z := by
  by_cases h : Z = 0
  · rw [h]; exact ConstantCopies.zero _
  · exact sc t x n Z h strict

variable [Nonempty ι] [Nonempty I]

/-- The available lengths only have to tend to infinity. With a different
choice of one block for each requested pair of rates, all sufficiently
large powers are obtained by repetition and pinning. -/
theorem ordinary_lift (sc : SpectralComparison O) (D : ℕ) :
    DiagonalLift O false D := by
  apply (lift_iff_real_blocks O false D).mpr
  intro t x k b h Z grow ord _sel tests err
  rw [ord rfl]
  apply from_blocks (K := K) (supply_unit S x 0)
  intro r c hr _hc
  let d := ∑ i, Fintype.card ((target S t).axis i)
  let Q := (c+2)*cutoff d r
  obtain ⟨m,hm,strict,small⟩ := ((grow.eventually_ge_atTop (4*r)).and
    (tests.and (err Q))).exists
  let X := target S t
  let E : Data K (Axis X.axis (b m)) := fun u => (power X.entries (b m) u : K) - Z m u
  refine ⟨b m,Z m,E,hm,sc.copies (t := t) (x := x) strict,fun u => by
    unfold E; ring, Or.inl ⟨?_,small⟩⟩
  intro u
  have hE : ‖E u‖ ≤ ((2:ℝ)^(Q*b m))⁻¹ := small u
  have h1 := hE.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have h2 := norm_sub_le (power X.entries (b m) u : K) (E u)
  have heq : (power X.entries (b m) u : K) - E u = Z m u := sub_sub_cancel _ _
  rw [heq] at h2
  exact h2.trans ((add_le_add (bit_norm (K := K) S t (b m) u) h1).trans (by norm_num))

/-- The arithmetic lift for a subsequence with denominator exponent at
most linear in the available length. High coefficients may be unbounded.
No selector budget is required in this regime. -/
theorem linear_grid_lift (sc : SpectralComparison O) {D : ℕ} (hd : 2 ≤ D) (even : 2 ∣ D)
    (t x : I → ℕ) (b h : ℕ → ℕ) (Z : ∀ m, Data K (Axis (target S t).axis (b m)))
    (grow : Tendsto b atTop atTop)
    (linear : ∃ H : ℕ, ∀ᶠ m in atTop, h m ≤ H * b m)
    (tests : ∀ᶠ m in atTop, ∀ f, O.eval f _ (Z m) <
      O.eval f _ (castData K (supply S x 0)) ^ b m)
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise true D (h m) (q*b m)
      (power (target S t).entries (b m) u) (Z m u)) :
    target S t ≤ supply S x 0 := by
  refine RealBlocks.rel ?_ (target S t).dyadic (supply S x 0).dyadic (target_unit S t)
  apply from_blocks (K := K) (supply_unit S x 0)
  intro r c hr _hc
  obtain ⟨H,hH⟩ := linear
  let d := ∑ i, Fintype.card ((target S t).axis i)
  let p := c*cutoff d r
  obtain ⟨m,hm,strict,grid,noise⟩ := ((grow.eventually_ge_atTop (4*r)).and
    (tests.and (hH.and (err (p+H+1))))).exists
  have pos : 0 < b m := by omega
  have room : h m < (p+H+1)*b m := by rw [add_mul,add_mul,one_mul]; omega
  have high := fun u => grid_exact hd even room
    (Nat.mul_le_mul_right (b m) (show p ≤ p+H+1 by omega))
    (show ∃ a : ℤ, power (target S t).entries (b m) u = a by
      rcases target_power_bit S t (b m) u with h₀|h₁
      · exact ⟨0,by simpa using h₀⟩
      · exact ⟨1,by simpa using h₁⟩) (noise u)
  refine ⟨b m,Z m,fun u => (power (target S t).entries (b m) u : K) - Z m u,hm,
    sc.copies (t := t) (x := x) strict, fun u => ?_,
    Or.inr ⟨fun u => (high u).1,fun u => (high u).2⟩⟩
  exact by ring

#print axioms SpectralComparison.copies
#print axioms ordinary_lift
#print axioms linear_grid_lift
end ATG.Lift
