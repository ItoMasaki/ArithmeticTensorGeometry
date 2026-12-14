import CompareMatrix

/-! For a pair of sites even non-strict domination of the rank
suffices. The filters below can use arbitrary diverging block lengths.
A family of auxiliary tests packages the weak inequality into the
strict interface of the integral lifting theorems. -/
noncomputable section
namespace ATG.Lift.Shared
open ATG.ModOrder ATG.Precision Filter
open scoped Topology

variable {A B : Bool → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  {K : Type} [RCLike K] {T : Tensor A} {X : Tensor B}

private def scaled (K : Type) [RCLike K] (p : Set.Ioi (1:ℝ)) : Evaluation Bool K :=
  fun _ _ Z => (p : ℝ) * (matrix true Z).rank

/-- Let the multiplier decrease to one to recover rank domination. -/
private theorem scaled_compare (A : Bool → Type) [∀ i, Fintype (A i)] (X : Tensor B) :
    FixedComparison (scaled K) A X := by
  intro n Z _ test
  let f := fun p : ℝ => p * (matrix true Z).rank
  let g := fun p : ℝ => (p * (matrix true (fun y => (X y : K))).rank) ^ n
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h : f ≤ᶠ[𝓝[>] (1:ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (test ⟨p,hp⟩).le
  have lim := le_of_tendsto_of_tendsto
    (hf.continuousAt.continuousWithinAt (s := Set.Ioi 1) (x := 1))
    (hg.continuousAt.continuousWithinAt (s := Set.Ioi 1) (x := 1)) h
  simp only [f,g,one_mul] at lim
  apply copies_of_rank X Z
  exact_mod_cast lim

omit [∀ i, Fintype (A i)] in
private theorem unit_pos (unit : ∃ u, X u = 1) :
    0 < ((matrix true (fun y => (X y : K))).rank : ℝ) := by
  apply (ATG.MatrixSpectrum.rankPoint K).positive
  obtain ⟨u,hu⟩ := unit
  intro eq
  have e := congrFun (congrFun eq (u true)) (fun i => u i.val)
  have h : combine true (u true) (fun i => u i.val) = u := by
    funext i
    cases i <;> simp [combine]
  change (X (combine true (u true) (fun i => u i.val)) : K) = 0 at e
  simp [h,hu] at e

variable {b : ℕ → ℕ} {Z : ∀ m, Data K (Axis A (b m))}

/-- For exponents above one the factor on the supply side is
strictly larger than the one on the target side. -/
private theorem scaled_tests (unit : ∃ u, X u = 1) (grow : Tendsto b atTop atTop)
    (ranks : ∀ᶠ m in atTop, (matrix true (Z m)).rank ≤
      (matrix true (fun y => (X y : K))).rank ^ b m) :
    ∀ᶠ m in atTop, StrictAt (scaled K) X (Z m) := by
  filter_upwards [grow.eventually_gt_atTop 1,ranks] with m hm hr
  intro p
  have hp : 1 < (p : ℝ) := p.property
  have hp' : (p : ℝ) < (p : ℝ) ^ b m := by simpa using pow_lt_pow_right₀ hp hm
  let r : ℝ := (matrix true (fun y => (X y : K))).rank
  have hr' : ((matrix true (Z m)).rank : ℝ) ≤ r ^ b m := by unfold r; exact_mod_cast hr
  change (p : ℝ) * (matrix true (Z m)).rank < ((p : ℝ) * r) ^ b m
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hr' (zero_le_one.trans hp.le)).trans_lt
    (mul_lt_mul_of_pos_right hp' (pow_pos (unit_pos (K := K) unit) _))


/-- Ordinary lifting for arbitrary integral two-site tensors with a
unit entry in the supply. No spectral comparison hypothesis is needed. -/
theorem integral_lift_of_rank (ht : IntEntries T) (hx : IntEntries X)
    (unit : ∃ u, X u = 1) (grow : Tendsto b atTop atTop)
    (ranks : ∀ᶠ m in atTop, (matrix true (Z m)).rank ≤
      (matrix true (fun y => (X y : K))).rank ^ b m)
    (small : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u,
      ‖(power T (b m) u : K) - Z m u‖ ≤ ((2:ℝ)^(q*b m))⁻¹) :
    Rel T X :=
  integral_lift ht hx unit (scaled_compare A X) grow (scaled_tests unit grow ranks) small

/-- The same weak rank test for arithmetic noise with linear
denominator growth and even modulus. -/
theorem integral_grid_lift_of_rank (ht : IntEntries T) (hx : IntEntries X)
    (unit : ∃ u, X u = 1) {D : ℕ} (hd : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto b atTop atTop) {h : ℕ → ℕ}
    (linear : ∃ H : ℕ, ∀ᶠ m in atTop, h m ≤ H * b m)
    (ranks : ∀ᶠ m in atTop, (matrix true (Z m)).rank ≤
      (matrix true (fun y => (X y : K))).rank ^ b m)
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise true D (h m) (q*b m)
      (power T (b m) u) (Z m u)) :
    Rel T X :=
  integral_grid_lift ht hx unit (scaled_compare A X) hd even grow linear
    (scaled_tests unit grow ranks) err

#print axioms integral_lift_of_rank
#print axioms integral_grid_lift_of_rank
end ATG.Lift.Shared
