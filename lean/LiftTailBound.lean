import LiftTailDigits

/-! Mixed-error corollaries. A general evaluation family still needs
spectral comparison. The high-precision estimate also uses Flat. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision ATG.Shared.Budgeted Filter Asymptotics

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [DecidableEq I] [Nonempty I] [RCLike K]
    {S : I → Finset ι} {D : ℕ} {O : Spectrum S K}

theorem mixed_diagonal (sc : SpectralComparison O) (base : 2 ≤ D) (even : 2 ∣ D) :
    DiagonalLift O true D :=
  grid_lift_of_digits sc (digit_construction base even)

theorem mixed_boundary (sc : SpectralComparison O) (base : 2 ≤ D) (even : 2 ∣ D)
    (t x : I → ℕ) (k : ℕ) (b h : ℕ → ℕ)
    (Z : ∀ m, Data K (Axis (target S t).axis (b m)))
    (grow : Tendsto b atTop atTop)
    (sel : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, bits (2+h m) ≤ (k+ε)*b m)
    (tests : ∀ᶠ m in atTop, ∀ f, O.eval f _ (Z m) <
      O.eval f _ (castData K (supply S x 0)) ^ b m)
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise true D (h m) (q*b m)
      (power (target S t).entries (b m) u) (Z m u)) :
    target S t ≤ supply S x k :=
  grid_boundary_of_digits sc (digit_construction base even) t x k b h Z grow sel tests err

variable {width : I → ℝ} {delta : ℝ}
    {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis}

theorem mixed_divisible (M : Flat S width delta) (sc : SpectralComparison O)
    (hw : ∀ i, 0 < width i) (hdelta : 0 < delta) (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound O width (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width i) -
      (c m + bits (2+h m) * delta))) =o[atTop] (fun m => (n m : ℝ)) :=
  divisible M (fun e => mixed_diagonal sc base e) hw hdelta base even grow hd growth hc bound fast err

#print axioms mixed_diagonal
#print axioms mixed_boundary
#print axioms mixed_divisible
end ATG.Lift
