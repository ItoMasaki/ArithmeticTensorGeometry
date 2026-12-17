import PrecisionBudget
import PrecisionRateGap
import PrecisionLoss
import PrecisionNoise

/-! General high-precision diagonal bound, conditional on the explicitly
stated subsequence lifting step. The proof constructs both fixed tensors,
restricts the arrays and errors, and uses monotonicity for ModOrder.Rel.
It does not assume an asymptotic cost inequality or an asymptotic gap. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Filter Asymptotics

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Nonempty I] [NormedField K] [CharZero K] {S : I → Finset ι}
  {width : I → ℝ} {delta : ℝ} {lattice : Bool} {D : ℕ}

def charge (lattice : Bool) (h : ℕ) : ℝ := if lattice then bits (2+h) else 0

theorem charge_nonneg (lattice : Bool) (h : ℕ) : 0 ≤ charge lattice h := by
  cases lattice
  · exact le_rfl
  · exact bits_nonneg _ (by omega)

/-- The subsequence lifting step, restricted to the actual fixed binary
targets and supplies needed below. No costs, geometric data or flat
evaluations occur in this proposition. A strict selector margin suffices. -/
def LiftTo (reach : Based ι → Based ι → Prop) (O : Spectrum S K) (lattice : Bool) (D : ℕ) : Prop :=
  ∀ (t x : I → ℕ) (k : ℕ) (b h : ℕ → ℕ)
    (Z : ∀ m, Data K (Axis (target S t).axis (b m))),
    Tendsto b atTop atTop →
    (lattice = false → k = 0) →
    (lattice = true → ∀ᶠ m in atTop, bits (2+h m) < (b m : ℝ) * k) →
    (∀ᶠ m in atTop, ∀ f, O.eval f _ (Z m) <
      O.eval f _ (castData K (supply S x 0)) ^ b m) →
    (∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise lattice D (h m) (q * b m)
      (power (target S t).entries (b m) u) (Z m u)) →
    reach (target S t) (supply S x k)

/-- The order on Based uses the explicit modular comparison tests. -/
abbrev DiagonalLift (O : Spectrum S K) (lattice : Bool) (D : ℕ) : Prop :=
  LiftTo (· ≤ ·) O lattice D

variable {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
  {Y : ∀ m, Data K (labels S (d m)).axis} {O : Spectrum S K}

/- Coordinate selection is uniform in the required precision and in the
spectral point. In particular it does not depend on an error decomposition. -/
omit [Fintype ι] in
private theorem cut {t x : I → ℕ} {s : ℝ} (hw : ∀ i, 0 < width i)
    (hx : ∀ i, s ≤ (x i : ℝ) * width i) (m b : ℕ) (hd : ∀ i, 0 < d m i)
    (bound : SpectralBound O width (Y m) (c m)) :
    ∃ Z : Data K (Axis (target S t).axis b),
      (∀ i, (b : ℝ) * t i ≤ bits (d m i)) →
      ((c m < b * s → ∀ f, O.eval f _ Z < O.eval f _ (castData K (supply S x 0)) ^ b) ∧
       (∀ (P : ℚ → K → Prop), (∀ u, P ((labels S (d m)).entries u) (Y m u)) →
         ∀ u, P (power (target S t).entries b u) (Z u))) := by
  by_cases fit : ∀ i, (b : ℝ) * t i ≤ bits (d m i)
  · obtain ⟨e, he⟩ := select_labels S (d m) t b hd fit
    refine ⟨fun u => Y m (fun i => e i (u i)), fun _ =>
      ⟨fun hc => O.strict hw bound hc hx e, ?_⟩⟩
    intro P hp u
    rw [← he]
    exact hp _
  · exact ⟨0, fun hfit => (fit hfit).elim⟩

/-- A lift restricted to growing subsequences of one denominator schedule.
The selector flag is independent of the error model, so a lift that uses
no selectors can prove a bound with no charge even on an integer grid. -/
def LiftOn (O : Spectrum S K) (lattice selector : Bool) (D : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ (u : ℕ → ℕ), Tendsto u atTop atTop →
  ∀ (t x : I → ℕ) (k : ℕ) (b : ℕ → ℕ)
    (Z : ∀ m, Data K (Axis (target S t).axis (b m))),
    Tendsto b atTop atTop →
    (selector = false → k = 0) →
    (selector = true → ∀ᶠ m in atTop, bits (2+h (u m)) < (b m : ℝ) * k) →
    (∀ᶠ m in atTop, ∀ f, O.eval f _ (Z m) <
      O.eval f _ (castData K (supply S x 0)) ^ b m) →
    (∀ q : ℕ, ∀ᶠ m in atTop, ∀ v, Noise lattice D (h (u m)) (q * b m)
      (power (target S t).entries (b m) v) (Z m v)) →
    target S t ≤ supply S x k

/-- The relative error may be arbitrarily small with an additive
constant depending on that tolerance. One tolerance is fixed before
extracting the modular comparison. -/
theorem high_precision_of_rate {selector : Bool} (test : PeakRateTest S width delta)
    (lift : LiftOn O lattice selector D h)
    (hw : ∀ i, 0 < width i) (hdelta : 0 < delta) (base : 2 ≤ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound O width (Y m) (c m))
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise lattice D (h m) (q * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width i) -
      (c m + charge selector (h m) * delta))) =o[atTop] (fun m => (n m : ℝ)) := by
  have constants (η : ℝ) : ∃ C : ℝ, 0 < η → ∀ t x k, target S t ≤ supply S x k →
      demandCost width t ≤ (1+η) * (peakCost width x + (k : ℝ) * delta) + C := by
    by_cases he : 0 < η
    · obtain ⟨C,hC⟩ := test η he
      exact ⟨C,fun _ => hC⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose overhead estimate using constants
  apply loss_of_no_gap (w := fun m => ∑ i, bits (d m i) * width i)
    (l := fun m => charge selector (h m)) (c := c) (delta := delta) grow
  intro ε he τ hτ bad
  obtain ⟨η,σ,b,t,x,k,s,hη,hσ,hb,ble,fit,budget,hx,sel,ord,gap⟩ :=
    fixed_blocks_rate (sizes := fun m i => bits (d (τ m) i)) (c := fun m => c (τ m))
      (l := fun m => charge selector (h (τ m))) overhead
      selector hw hdelta (grow.comp hτ) (fun m i => bits_nonneg _ (hd _ _))
      (fun m => hc _) (fun _ => charge_nonneg _ _) (growth.comp_tendsto hτ)
      he (Eventually.of_forall bad)
  let u (m : ℕ) := τ (σ m)
  have hu : Tendsto u atTop atTop := hτ.comp hσ
  choose Z hZ using fun m => cut (t := t) hw hx (u m) (b m) (hd _) (bound _)
  have rel : target S t ≤ supply S x k := by
    refine lift u hu t x k b Z hb ord ?_ ?_ ?_
    · intro eq
      simpa only [charge, eq, if_true, u] using sel eq
    · filter_upwards [fit,budget] with m hm hcost
      exact (hZ m hm).1 hcost
    · intro q
      filter_upwards [fit, hu.eventually (err q)] with m hm herr
      refine (hZ m hm).2 _ (fun v => ?_)
      exact (herr v).mono base (Nat.mul_le_mul_left q (ble m))
  obtain ⟨i,hi⟩ := peak_at width x
  have price := estimate η hη t x k rel
  rw [hi] at price
  exact (not_le.mpr (gap i)) price

/-- Only comparisons with a target on the left and a supply on the right
enter the contradiction. No other comparison of prices is used. -/
theorem high_precision_of_tests {selector : Bool} (overhead : ℝ)
    (test : ∀ (t x : I → ℕ) (k : ℕ), target S t ≤ supply S x k →
      ∃ i, ∑ j, (t j : ℝ) * width j ≤ (x i : ℝ) * width i + overhead + k * delta)
    (lift : LiftOn O lattice selector D h)
    (hw : ∀ i, 0 < width i) (hdelta : 0 < delta) (base : 2 ≤ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound O width (Y m) (c m))
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise lattice D (h m) (q * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width i) -
      (c m + charge selector (h m) * delta))) =o[atTop] (fun m => (n m : ℝ)) := by
  have peak : PeakTest S width delta overhead := (peakTest_iff_branch S).mpr test
  exact high_precision_of_rate (selector := selector) (h := h) (peak.rate hw hdelta)
    lift hw hdelta base grow hd growth hc bound err

/-- Only lifts along the extracted subsequences enter the contradiction. -/
theorem high_precision_on {selector : Bool} (M : Flat S width delta)
    (lift : LiftOn O lattice selector D h)
    (hw : ∀ i, 0 < width i) (hdelta : 0 < delta) (base : 2 ≤ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound O width (Y m) (c m))
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise lattice D (h m) (q * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width i) -
      (c m + charge selector (h m) * delta))) =o[atTop] (fun m => (n m : ℝ)) :=
  high_precision_of_tests (M.scale * bits (Fintype.card I))
    (fun _ _ _ => M.compare) lift hw hdelta base grow hd growth hc bound err

/-- A positive linear deficit is impossible. We pass to a common
subsequence for all supports, rates, and the denominator charge. -/
theorem high_precision (M : Flat S width delta) (lift : DiagonalLift O lattice D)
    (hw : ∀ i, 0 < width i) (hdelta : 0 < delta) (base : 2 ≤ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound O width (Y m) (c m))
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise lattice D (h m) (q * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width i) -
      (c m + charge lattice (h m) * delta))) =o[atTop] (fun m => (n m : ℝ)) := by
  exact high_precision_on (selector := lattice) (h := h) M
    (fun u _ t x k b => lift t x k b (fun m => h (u m))) hw hdelta base grow hd growth hc bound err

/-- Ordinary absolute error, with no charge for a selector. -/
theorem ordinary (M : Flat S width delta) (lift : DiagonalLift O false 2)
    (hw : ∀ i, 0 < width i) (hdelta : 0 < delta)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound O width (Y m) (c m))
    (err : ∀ r : ℝ, 0 < r → ∀ᶠ m in atTop, ∀ u,
      ‖((labels S (d m)).entries u : K) - Y m u‖ ≤ Real.exp (-r * n m)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width i) - c m))
      =o[atTop] (fun m => (n m : ℝ)) := by
  simpa only [charge, Bool.false_eq_true, if_false, zero_mul, add_zero] using
    high_precision (h := fun _ => 0) M lift hw hdelta le_rfl grow hd growth hc bound
      (ordinary_eventually_noise (Y := fun m => (labels S (d m)).entries) err 2 (fun _ => 0))

/-- A rate tending to infinity, unbounded high coefficients and an
explicit cost for the exponent clearing the denominator of the low term.
The lift is needed only for the chosen even radix. -/
theorem divisible (M : Flat S width delta) (lift : 2 ∣ D → DiagonalLift O true D)
    (hw : ∀ i, 0 < width i) (hdelta : 0 < delta) (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound O width (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width i) -
      (c m + bits (2+h m) * delta))) =o[atTop] (fun m => (n m : ℝ)) :=
  high_precision (h := h) M (lift even) hw hdelta base grow hd growth hc bound
    (RatedNoise.eventually_noise (Y := fun m => (labels S (d m)).entries) base fast err)

#print axioms charge_nonneg
#print axioms high_precision_of_rate
#print axioms high_precision_of_tests
#print axioms high_precision_on
#print axioms high_precision
#print axioms ordinary
#print axioms divisible
end ATG.Precision
