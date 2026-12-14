import LiftTailStep

noncomputable section
namespace ATG.Shared.Budgeted
open Finset ATG.Radix Schedule Budget
variable {I P : Type} [DecidableEq I] [Fintype P] {B : Budget I} {S : Schedule P}
  {R : Rules B P} {v : Values I P} (m : Matches R S v)
  {l a E : ℕ} {τ : ℝ}
  (ht : 0 ≤ τ)
  (discard : (B.D : ℝ)^(B.M+R.h*(R.r-1)) * (B.D : ℝ)^E * R.ν^(B.cut+1) ≤ τ)
  (prec : (B.D : ℝ)^B.hi * B.cap * R.ε ≤ τ)
  (mass : ∀ t q, Disjoint t q → ∀ p, |(v t q p : ℝ)| ≤ (B.D : ℝ)^(l+a*(t ∪ q).card))
include m ht discard prec mass

theorem recursive (g : ℕ) (s : Finset I) (d u : ℤ) (res : Reserve B.D l a E g s.card u)
    (fuel : s.card ≤ g*R.r) (room : R.Room g d u) :
    S.Near (B.term d u s) ((u:ℝ)*S.walk v B.N g s d)
      ((1+2*(g:ℝ))^s.card * ((1+(Fintype.card P : ℝ))^g*τ)) := by

  induction g generalizing s d u with
  | zero =>
    apply same _ (by positivity)
    rw [walk,m.base,term]
    ring
  | succ g ih =>
    have le : τ ≤ (1+2*((g+1:ℕ):ℝ))^s.card * ((1+(Fintype.card P : ℝ))^(g+1)*τ) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left ht (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) (one_le_pow₀ (by simp)))
    rw [walk,m.cut,m.modulus,m.grid,m.step]
    by_cases few : s.card ≤ B.cut
    · rw [if_pos few,m.base]
      apply same _ (ht.trans le)
      unfold term
      ring
    rw [if_neg few]
    by_cases low : d < ((B.M+R.h*(R.r-1) : ℕ) : ℤ)
    · rw [if_pos low,mul_zero]
      exact enlarge (tiny (s := s) S (res.bound R.baseOne) discard (by omega) low) le
    rw [if_neg low,mul_sum]
    have split : (∏ i ∈ s, B.N i) = ∏ i ∈ s, (-R.A i + (R.Z i : ℝ)) :=
      prod_congr rfl fun i _ => by rw [R.radix]; ring
    unfold term
    rw [split,prod_add,mul_sum,show 1+2*((g+1:ℕ):ℝ) = 1+(1+(1+2*(g:ℝ))) by push_cast; ring]
    apply subs
    intro t ht₁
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
    apply subs
    intro q hq
    rw [← mul_assoc (∏ i ∈ t, -R.A i)]
    refine enlarge (process prec _ room (R.groups t q) ?_) (charge (by simp) ht rfl)
    intro p
    have tiny := card_le_card (sdiff_subset : (s \ t) \ q ⊆ s \ t)
    rw [card_sdiff ht₁] at tiny
    rw [Nat.succ_mul] at fuel
    have dis : Disjoint t q := disjoint_sdiff_self_right.mono_right hq
    have both := union_subset ht₁ (hq.trans sdiff_subset)
    have step := res.step (mass t q dis p) (card_le_card both)
    rw [← card_sdiff both,show s \ (t ∪ q) = (s \ t) \ q by ext; simp; tauto] at step
    have room' := R.descend room (R.groups t q) p
    rw [m.shift,m.digits] at room' ⊢
    have next := ih _ _ _ step (by omega) room'
    rw [Int.cast_mul,mul_assoc] at next
    exact next

/-- Initial expansion of the integral positions, before the first return.
There is no lower size constraint on the first processed group. -/
theorem initial (b g : ℕ) (s : Finset I) (d u : ℤ) (size : s.card ≤ b)
    (res : Reserve B.D l a E (g+1) s.card u)
    (fuel : b ≤ g*R.r) (room : R.Room (g+1) d u) :
    S.Near ((B.D : ℝ)^d * u * ∏ i ∈ s, (R.Z i : ℝ)) ((u:ℝ)*S.start v B.N g s d)
      ((2+2*(g:ℝ))^b * (1+(Fintype.card P : ℝ))^(g+1) * τ) := by
  rw [mul_assoc ((2+2*(g:ℝ))^b),show 2+2*(g:ℝ) = 1+(1+2*(g:ℝ)) by ring]
  refine enlarge ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show 1 ≤ 1+(1+2*(g:ℝ)) by linarith [Nat.cast_nonneg (α := ℝ) g]) size) (by positivity))
  have split : (∏ i ∈ s, (R.Z i : ℝ)) = ∏ i ∈ s, (R.A i + B.N i) :=
    prod_congr rfl fun i _ => R.radix i
  rw [split,prod_add,mul_sum,start,mul_sum]
  apply subs
  intro t ht₁
  rw [← one_mul (∏ i ∈ t, R.A i),← prod_empty (f := fun i => -R.A i)]
  refine enlarge (process prec _ room (R.groups ∅ t) ?_) (charge (by simp) ht rfl)
  intro p
  have small := (card_le_card (sdiff_subset : s \ t ⊆ s)).trans size
  have mx := mass ∅ t (by simp) p
  rw [empty_union] at mx
  have step := res.step mx (card_le_card ht₁)
  rw [← card_sdiff ht₁] at step
  have room' := R.descend room (R.groups ∅ t) p
  rw [m.shift,m.digits] at room' ⊢
  have next := recursive m ‹0 ≤ τ› discard prec mass g _ _ _ step (small.trans fuel) room'
  rw [Int.cast_mul,mul_assoc] at next
  exact next

#print axioms recursive
#print axioms initial
end ATG.Shared.Budgeted
