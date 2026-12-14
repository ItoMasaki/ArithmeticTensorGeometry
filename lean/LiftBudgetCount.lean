import LiftSharedFresh
import LiftRadixCount

/-! Count actual list entries, including multiplicities. Each fresh position
gets two extra choices per return. The plane index is paid once per group. -/
noncomputable section
namespace ATG.Shared
open Finset ATG.Radix

theorem gather_length {α β : Type} (s : Finset α) (f : α → List β) :
    (gather s f).length = ∑ i ∈ s, (f i).length := by
  rw [← sum_map_toList]
  unfold gather
  induction s.toList with
  | nil => simp
  | cons i l ih => simp [ih]

variable {I P : Type} [DecidableEq I] [Fintype P]

theorem subset_charge (s : Finset I) (z c : ℕ) :
    (∑ t ∈ s.powerset, z^(s \ t).card * c) = (1+z)^s.card * c := by
  rw [← sum_mul]
  have h := Finset.prod_add (fun _ : I => (1:ℕ)) (fun _ => z) s
  simpa using congrArg (fun n => n*c) h.symm

namespace Schedule
variable (S : Schedule P)

theorem route_count (g : ℕ) (s : Finset I) (d : ℤ) :
    (S.routes g s d).length ≤ (1+2*g)^s.card * (1+Fintype.card P)^g := by
  induction g generalizing s d with
  | zero => simp [routes]
  | succ g ih =>
    rw [routes]
    split
    · simp only [List.length_singleton]
      exact Nat.succ_le_of_lt (by positivity)
    split
    · simp
    rw [gather_length,show 1+2*(g+1) = 1+(1+(1+2*g)) by omega,← subset_charge]
    refine sum_le_sum fun t _ => ?_
    split
    · simp
    rw [gather_length,← subset_charge]
    refine sum_le_sum fun q _ => ?_
    rw [gather_length]
    let r := (s \ t) \ q
    calc
      _ ≤ ∑ _ : P, (1+2*g)^r.card * (1+Fintype.card P)^g :=
        sum_le_sum fun p _ => by rw [List.length_map]; exact ih _ _
      _ ≤ _ := by
        rw [sum_const,card_univ,smul_eq_mul,pow_succ',mul_left_comm (Fintype.card P)]
        simp only [r]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem initial_count (g : ℕ) (s : Finset I) (d : ℤ) :
    (S.initialRoutes g s d).length ≤ (2+2*g)^s.card * (1+Fintype.card P)^(g+1) := by
  rw [initialRoutes,gather_length,show 2+2*g = 1+(1+2*g) by omega,← subset_charge]
  refine sum_le_sum fun t _ => ?_
  rw [gather_length]
  calc
    _ ≤ ∑ _ : P, (1+2*g)^(s \ t).card * (1+Fintype.card P)^g :=
      sum_le_sum fun p _ => by rw [List.length_map]; exact S.route_count _ _ _
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul,pow_succ',mul_left_comm (Fintype.card P)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem histories_count {b q H₀ : ℕ} (g : ℕ) (hq : 0 < q) (hm : S.M ≤ H₀*b) :
    (S.histories (Fin b) q g).length ≤
      (4*(H₀+1))^b * ((2+2*g)^b * (1+Fintype.card P)^(g+1)) := by
  rw [histories,gather_length]
  refine le_trans (sum_le_sum (g := fun _ => (2+2*g)^b * (1+Fintype.card P)^(g+1))
    (fun p _ => ?_)) ?_
  · rw [List.length_map]
    exact (S.initial_count _ _ _).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by simpa using card_le_univ (activePos p)ᶜ)))
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (survivor_count hq hm)

#print axioms histories_count
end Schedule
end ATG.Shared
