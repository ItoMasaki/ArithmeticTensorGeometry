import LiftSeparated
import LiftRemainder

/-! Fixed integral tensors on arbitrary finite sites. The strict test
is used only to obtain exact restrictions of powers of one approximant.
No unit entry or bound of one is required on the target. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Filter Finset

variable {ι K : Type} [RCLike K] [Fintype ι] [DecidableEq ι]
  {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  {T : Tensor A} {X : Tensor B}

def IntEntries (T : Tensor A) : Prop := ∀ u, ∃ z : ℤ, T u = z

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
theorem IntEntries.power_int (ht : IntEntries T) (n : ℕ) (u : Key (Axis A n)) :
    ∃ z : ℤ, power T n u = z := by
  choose z hz using ht
  refine ⟨∏ j, z (fun i => u i j), ?_⟩
  simp only [power, hz, Int.cast_prod]

omit [DecidableEq ι] in
theorem IntEntries.dyadic (ht : IntEntries T) : Dyadic T := by
  obtain ⟨G,hG⟩ := data_bound (fun u => (T u : ℝ))
  refine ⟨G, fun u => ⟨?_, ?_⟩⟩
  · have h := hG u
    rw [Real.norm_eq_abs] at h
    exact_mod_cast h
  · obtain ⟨z,hz⟩ := ht u
    refine ⟨z * 2^G, ?_⟩
    rw [hz]
    push_cast
    rfl

/-- The part of the ordinary spectral comparison theorem used at a
fixed supply and target format. The point family and its evaluations
are explicit parameters, so the comparison cannot be inferred from
coordinate selection alone. -/
abbrev Evaluation (ι K : Type) := (C : ι → Type) → [∀ i, Fintype (C i)] → Data K C → ℝ

variable {P : Type*} {f : P → Evaluation ι K}

def StrictAt (f : P → Evaluation ι K) (X : Tensor B) {n : ℕ} (Z : Data K (Axis A n)) : Prop :=
  ∀ p, f p _ Z < f p _ (fun u => (X u : K)) ^ n

def FixedComparison (f : P → Evaluation ι K) (A : ι → Type) [∀ i, Fintype (A i)]
    (X : Tensor B) : Prop :=
  ∀ (n : ℕ) (Z : Data K (Axis A n)), Z ≠ 0 → StrictAt f X Z →
    ConstantCopies (power X n) Z

theorem FixedComparison.copies (sc : FixedComparison f A X)
    {n : ℕ} {Z : Data K (Axis A n)} (test : StrictAt f X Z) :
    ConstantCopies (power X n) Z := by
  by_cases hz : Z = 0
  · rw [hz]; exact ConstantCopies.zero _
  · exact sc n Z hz test

variable [Nonempty ι] {b : ℕ → ℕ} {Z : ∀ m, Data K (Axis A (b m))}

/-- An integral target may have entries larger than one. Charge a
linear number of extra magnitude bits for its powers, and take the
divisible error to be zero in the mixed estimate. -/
theorem integral_blocks (ht : IntEntries T) (unit : ∃ u, X u = 1)
    (sc : FixedComparison f A X) (grow : Tendsto b atTop atTop)
    (tests : ∀ᶠ m in atTop, StrictAt f X (Z m))
    (small : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u,
      ‖(power T (b m) u : K) - Z m u‖ ≤ ((2:ℝ)^(q*b m))⁻¹) :
    RealBlocks T X := by
  obtain ⟨G,hG⟩ := data_bound (fun u => (T u : K))
  intro r hr c _hc
  let D := mixCutoff (∑ i, Fintype.card (A i)) r
  let q := (c+G+3)*D
  obtain ⟨m,hm,strict,err⟩ := ((grow.eventually_ge_atTop (8*r)).and
    (tests.and (small q))).exists
  let n := b m
  have pos : 0 < n := by unfold n; omega
  let N : Data K (Axis A n) := fun u => (power T n u : K) - Z m u
  have eq (u) : (power T n u : K) = Z m u + N u := by unfold N; ring
  have hint (u) : ∃ z : ℤ, Z m u + N u = z := by
    obtain ⟨z,hz⟩ := ht.power_int n u
    exact ⟨z, by rw [← eq, hz, Rat.cast_intCast]⟩
  have hz (u) : ‖Z m u‖ ≤ 2^(G*n+1) := by
    have bound : ‖(power T n u : K)‖ ≤ 2^(G*n) := by
      rw [power, Rat.cast_prod, norm_prod, pow_mul]
      simpa using (prod_le_prod (s := univ (α := Fin n))
        (f := fun j => ‖(T (fun i => u i j) : K)‖) (g := fun _ => (2:ℝ)^G)
        (fun _ _ => norm_nonneg _) (fun j _ => hG _))
    have le : ‖N u‖ ≤ 2^(G*n) := (err u).trans
      ((inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans (one_le_pow₀ (by norm_num)))
    have sub : (power T n u : K) - N u = Z m u := sub_sub_cancel _ _
    have h := norm_sub_le (power T n u : K) (N u)
    rw [sub] at h
    exact h.trans ((add_le_add bound le).trans (by rw [pow_succ]; linarith))
  have room : (c*n + (G*n+1) + 2)*D ≤ q*n := by
    unfold q
    rw [mul_right_comm (c+G+3) D]
    apply Nat.mul_le_mul_right
    rw [add_mul (c+G), add_mul c]; omega
  obtain ⟨L,hL⟩ := repeat_mixed (X := T) (P := fun _ => 0) unit hr hm
    (sc.copies strict) (fun u => by rw [add_zero]; exact eq u) hint
    (fun _ => ⟨0,by simp⟩) hz (fun _ => by simp)
    (fun u => (err u).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) room)))
  exact ⟨n,L,pos,hL⟩

theorem integral_grid_blocks (ht : IntEntries T) (unit : ∃ u, X u = 1)
    (sc : FixedComparison f A X) {D : ℕ} (hd : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto b atTop atTop) {h : ℕ → ℕ}
    (linear : ∃ H : ℕ, ∀ᶠ m in atTop, h m ≤ H * b m)
    (tests : ∀ᶠ m in atTop, StrictAt f X (Z m))
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise true D (h m) (q*b m)
      (power T (b m) u) (Z m u)) :
    RealBlocks T X := by
  apply from_blocks (K := K) unit
  intro r c hr _hc
  obtain ⟨H,hH⟩ := linear
  let p := c*cutoff (∑ i, Fintype.card (A i)) r
  obtain ⟨m,hm,strict,grid,noise⟩ := ((grow.eventually_ge_atTop (4*r)).and
    (tests.and (hH.and (err (p+H+1))))).exists
  have room : h m < (p+H+1)*b m := by rw [add_mul,add_mul,one_mul]; omega
  have high := fun u => grid_exact hd even room
    (Nat.mul_le_mul_right (b m) (show p ≤ p+H+1 by omega))
    (ht.power_int (b m) u) (noise u)
  refine ⟨b m,Z m,fun u => (power T (b m) u : K) - Z m u,hm,
    sc.copies strict, fun u => ?_, Or.inr ⟨fun u => (high u).1,fun u => (high u).2⟩⟩
  ring

#print axioms IntEntries.dyadic
#print axioms integral_blocks
#print axioms integral_grid_blocks

/-- Ordinary lifting for arbitrary integral targets and supplies. -/
theorem integral_lift (ht : IntEntries T) (hx : IntEntries X) (unit : ∃ u, X u = 1)
    (sc : FixedComparison f A X) (grow : Tendsto b atTop atTop)
    (tests : ∀ᶠ m in atTop, StrictAt f X (Z m))
    (small : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u,
      ‖(power T (b m) u : K) - Z m u‖ ≤ ((2:ℝ)^(q*b m))⁻¹) :
    Rel T X :=
  ((integral_blocks ht unit sc grow tests small).batches hx.dyadic).rel_of_supply_unit
    ht.dyadic hx.dyadic unit

/-- Arithmetic lifting for arbitrary integral targets and supplies when the
clearing exponent grows at most linearly. No selector is needed. -/
theorem integral_grid_lift (ht : IntEntries T) (hx : IntEntries X) (unit : ∃ u, X u = 1)
    (sc : FixedComparison f A X) {D : ℕ} (hd : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto b atTop atTop) {h : ℕ → ℕ}
    (linear : ∃ H : ℕ, ∀ᶠ m in atTop, h m ≤ H * b m)
    (tests : ∀ᶠ m in atTop, StrictAt f X (Z m))
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise true D (h m) (q*b m)
      (power T (b m) u) (Z m u)) :
    Rel T X :=
  ((integral_grid_blocks ht unit sc hd even grow linear tests err).batches hx.dyadic
    ).rel_of_supply_unit ht.dyadic hx.dyadic unit

#print axioms integral_lift
#print axioms integral_grid_lift
end ATG.Lift
