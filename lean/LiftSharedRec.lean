import LiftSharedStep

noncomputable section
namespace ATG.Shared.Matches
open Finset ATG.Radix Schedule Budget Rules
variable {I P : Type} [DecidableEq I] [Fintype P] {B : Budget I} {S : Schedule P}
  {R : Rules B P} {v : Values I P} (m : Matches R S v)
include m

theorem recursive (b g : ℕ) (s : Finset I) (d u : ℤ) (size : s.card ≤ b)
    (fuel : s.card ≤ g*R.r) (room : R.Room g d u) :
    S.Near (B.term d u s) ((u:ℝ)*S.walk v B.N g s d) (R.cost b g) := by

  induction g generalizing s d u with
  | zero =>
    simp only [zero_mul] at fuel
    apply same _ (R.cost_bounds b 0).1
    rw [walk,m.base,term]
    ring
  | succ g ih =>
    obtain ⟨nn,ht⟩ := R.cost_bounds b (g+1)
    rw [walk,m.cut,m.modulus,m.grid,m.step]
    by_cases few : s.card ≤ B.cut
    · rw [if_pos few,m.base]
      apply same _ nn
      unfold term
      ring
    rw [if_neg few]
    by_cases low : d < ((B.M+R.h*(R.r-1) : ℕ) : ℤ)
    · rw [if_pos low,mul_zero]
      obtain ⟨z,h⟩ := tiny (s := s) S room (by omega) low
      exact ⟨z,h.trans ht⟩
    rw [if_neg low,mul_sum]
    have pos := (R.cost_bounds b g).1
    have tau := R.tau
    have split : (∏ i ∈ s, B.N i) = ∏ i ∈ s, (-R.A i + (R.Z i : ℝ)) :=
      prod_congr rfl fun i _ => by rw [R.radix]; ring
    unfold term
    rw [split,prod_add,mul_sum,cost]
    apply subsets _ _ _ size (by positivity)
    intro t ht
    by_cases small : t.card < R.r
    · have pay := Nat.mul_le_mul_left R.h (show t.card ≤ R.r-1 by omega)
      obtain ⟨z,eq⟩ := absorb R.A R.Z R.grid t (s \ t) u
        (M := B.M) (d := d) (by omega)
      rw [eq,if_pos small,mul_zero]
      refine ⟨z,?_⟩
      rw [m.base,m.modulus,add_zero,sub_self,abs_zero]
      positivity
    rw [if_neg small,mul_sum]
    have expand : (∏ i ∈ s \ t, (R.Z i : ℝ)) = ∏ i ∈ s \ t, (R.A i + B.N i) :=
      prod_congr rfl fun i _ => R.radix i
    rw [expand,prod_add,mul_sum,mul_sum]
    apply subsets _ _ _ ((card_le_card sdiff_subset).trans size) (by positivity)
    intro q hq
    rw [← mul_assoc (∏ i ∈ t, -R.A i)]
    apply process _ room (R.groups t q)
    intro p
    have tiny := card_le_card (sdiff_subset : (s \ t) \ q ⊆ s \ t)
    rw [card_sdiff ht] at tiny
    rw [Nat.succ_mul] at fuel
    have res := ih ((s \ t) \ q) _ _ (by omega) (by omega) (R.descend room (R.groups t q) p)
    rw [m.shift,m.digits,Int.cast_mul,mul_assoc] at res
    rw [m.shift,m.digits]
    exact res

/-- Initial expansion of the integral positions, before the first return.
There is no lower size constraint on the first processed group. -/
theorem initial (b g : ℕ) (s : Finset I) (d u : ℤ) (size : s.card ≤ b)
    (fuel : b ≤ g*R.r) (room : R.Room (g+1) d u) :
    S.Near ((B.D : ℝ)^d * u * ∏ i ∈ s, (R.Z i : ℝ)) ((u:ℝ)*S.start v B.N g s d)
      (2^b * (R.τ + Fintype.card P * R.cost b g)) := by

  have pos := (R.cost_bounds b g).1
  have tau := R.tau
  have split : (∏ i ∈ s, (R.Z i : ℝ)) = ∏ i ∈ s, (R.A i + B.N i) :=
    prod_congr rfl fun i _ => R.radix i
  rw [split,prod_add,mul_sum,start,mul_sum]
  apply subsets _ _ _ size (by positivity)
  intro t ht
  rw [← one_mul (∏ i ∈ t, R.A i),← prod_empty (f := fun i => -R.A i)]
  apply process _ room (R.groups ∅ t)
  intro p
  have small := (card_le_card (sdiff_subset : s \ t ⊆ s)).trans size
  have res := m.recursive b g _ _ _ small (small.trans fuel) (R.descend room (R.groups ∅ t) p)
  rw [m.shift,m.digits,Int.cast_mul,mul_assoc] at res
  rw [m.shift,m.digits]
  exact res

#print axioms recursive
#print axioms initial
end ATG.Shared.Matches
