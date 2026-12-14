import LiftRadixStep

/-! Expand Z - A, remove lattice words, expand the remaining Z positions,
and round one new group before recurring on strictly fewer pending sites. -/
noncomputable section
namespace ATG.Radix.Rules
open Finset Budget

variable {I P : Type} [Fintype P] {B : Budget I}
variable (R : Rules B P)

def cost (b : ℕ) : ℕ → ℝ
  | 0 => R.τ
  | g+1 => 2^b * (2^b * (R.τ + Fintype.card P * cost b g))

theorem cost_bounds (b g : ℕ) : 0 ≤ R.cost b g ∧ R.τ ≤ R.cost b g := by
  have h := R.tau
  induction g with
  | zero => exact ⟨h,le_rfl⟩
  | succ g ih =>
    have prev := ih.1
    rw [cost]
    have two : (1 : ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
    have z : 0 ≤ R.τ + Fintype.card P * R.cost b g := by positivity
    refine ⟨by positivity,?_⟩
    exact (le_add_of_nonneg_right (by positivity)).trans
      ((le_mul_of_one_le_left z two).trans (le_mul_of_one_le_left (by positivity) two))


theorem sumSubsets {E : ℝ} {b : ℕ} (s : Finset I) (f : Finset I → ℝ)
    (hs : s.card ≤ b) (he : 0 ≤ E) (cert : ∀ t ⊆ s, B.Cert (f t) E) :
    B.Cert (∑ t ∈ s.powerset, f t) (2^b * E) := by
  apply (certSum s.powerset f (fun t ht => cert t (mem_powerset.mp ht))).mono
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) he

theorem recursive (b g : ℕ) (s : Finset I) (d u : ℤ) (size : s.card ≤ b)
    (fuel : s.card ≤ g*R.r) (room : R.Room g d u) :
    B.Cert (B.term d u s) (R.cost b g) := by
  classical
  induction g generalizing s d u with
  | zero =>
    simp only [zero_mul] at fuel
    obtain ⟨hl,hh,hu⟩ := R.basic room
    exact (keep hl hh hu (by omega)).mono (R.cost_bounds b 0).1
  | succ g ih =>
    obtain ⟨nn,ht⟩ := R.cost_bounds b (g+1)
    by_cases few : s.card ≤ B.cut
    · obtain ⟨hl,hh,hu⟩ := R.basic room
      exact (keep hl hh hu few).mono nn
    by_cases low : d < ((B.M+R.h*(R.r-1) : ℕ) : ℤ)
    · exact (R.tiny room (by omega) low).mono ht
    have pos := (R.cost_bounds b g).1
    have tau := R.tau
    have split : (∏ i ∈ s, B.N i) = ∏ i ∈ s, (-R.A i + (R.Z i : ℝ)) :=
      prod_congr rfl fun i _ => by rw [R.radix]; ring
    unfold term
    rw [split,prod_add,mul_sum,cost]
    apply sumSubsets _ _ size (by positivity)
    intro t ht
    by_cases small : t.card < R.r
    · have pay := Nat.mul_le_mul_left R.h (show t.card ≤ R.r-1 by omega)
      obtain ⟨z,eq⟩ := absorb R.A R.Z R.grid t (s \ t) u
        (M := B.M) (d := d) (by omega)
      rw [eq]
      exact (lattice z).mono (by positivity)
    have expand : (∏ i ∈ s \ t, (R.Z i : ℝ)) = ∏ i ∈ s \ t, (R.A i + B.N i) :=
      prod_congr rfl fun i _ => R.radix i
    rw [expand,prod_add,mul_sum,mul_sum]
    apply sumSubsets _ _ ((card_le_card sdiff_subset).trans size) (by positivity)
    intro q hq
    rw [← mul_assoc (∏ i ∈ t, -R.A i)]
    apply R.process room (R.groups t q)
    intro p
    have tiny := card_le_card (sdiff_subset : (s \ t) \ q ⊆ s \ t)
    rw [card_sdiff ht] at tiny
    rw [Nat.succ_mul] at fuel
    exact ih _ _ _ (by omega) (by omega) (R.descend room (R.groups t q) p)

/-- Initial expansion of the integral positions, before the first return.
There is no lower size constraint on the first processed group. -/
theorem initial (b g : ℕ) (s : Finset I) (d u : ℤ) (size : s.card ≤ b)
    (fuel : b ≤ g*R.r) (room : R.Room (g+1) d u) :
    B.Cert ((B.D : ℝ)^d * u * ∏ i ∈ s, (R.Z i : ℝ))
      (2^b * (R.τ + Fintype.card P * R.cost b g)) := by
  classical
  have pos := (R.cost_bounds b g).1
  have tau := R.tau
  have split : (∏ i ∈ s, (R.Z i : ℝ)) = ∏ i ∈ s, (R.A i + B.N i) :=
    prod_congr rfl fun i _ => R.radix i
  rw [split,prod_add,mul_sum]
  apply sumSubsets _ _ size (by positivity)
  intro t ht
  have G := R.groups ∅ t
  simp only [prod_empty,one_mul] at G
  apply R.process room G
  intro p
  have small := (card_le_card (sdiff_subset : s \ t ⊆ s)).trans size
  exact R.recursive b g _ _ _ small (small.trans fuel) (R.descend room G p)

#print axioms recursive
#print axioms initial
end ATG.Radix.Rules
