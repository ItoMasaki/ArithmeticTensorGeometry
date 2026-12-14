import LiftSharedSchedule

/-! Charge a subset by its remaining positions. Adding a choice for each
position then increases the base of the bound by one. -/
noncomputable section
namespace ATG.Shared.Budgeted
open Finset

theorem subs {I P : Type} [DecidableEq I] {S : Schedule P} {z c : ℝ}
    (s : Finset I) (f g : Finset I → ℝ)
    (ok : ∀ t ⊆ s, S.Near (f t) (g t) (z^(s \ t).card * c)) :
    S.Near (∑ t ∈ s.powerset, f t) (∑ t ∈ s.powerset, g t) ((1+z)^s.card * c) := by
  classical
  unfold Schedule.Near at ok
  choose! k hk using ok
  refine ⟨∑ t ∈ s.powerset, k t,?_⟩
  rw [Int.cast_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun t ht => hk t (mem_powerset.mp ht)).trans_eq ?_)
  rw [← sum_mul]
  have h := Finset.prod_add (fun _ : I => (1 : ℝ)) (fun _ => z) s
  simpa using congrArg (fun a => a*c) h.symm

theorem charge {z c τ : ℝ} {m w g : ℕ} (hz : 1 ≤ z) (ht : 0 ≤ τ)
    (hc : c = (1+(w:ℝ))^g * τ) :
    τ + w*(z^m*c) ≤ z^m*((1+(w:ℝ))^(g+1)*τ) := by
  have h : τ ≤ z^m*c := by
    rw [hc,← mul_assoc]
    exact le_mul_of_one_le_left ht
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hz)
        (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  refine (add_le_add_right h _).trans_eq ?_
  rw [hc,pow_succ]
  ring

#print axioms subs
#print axioms charge
end ATG.Shared.Budgeted
