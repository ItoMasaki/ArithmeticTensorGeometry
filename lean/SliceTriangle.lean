import SliceWordChoice
import SliceWords

/-! Exact restrictions for the triangle price gap. The comparison
below requires equality at every entry. The two-error modular order
has a weaker approximation condition. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Precision ATG.Geo.TriangleGap

variable {J : Type} [Fintype J] {m n : ℕ}

/-- Every exact rational restriction from supply power n
to demand power m must pay for the difference in slice counts. -/
theorem triangle_exact_cost
    (f : Maps (Axis (target edges (fun _ => 3)).axis m)
      (Axis (supply edges (fun _ => 6) 0).axis n) J)
    (eq : run f (power (supply edges (fun _ => 6) 0).entries n) =
      power (target edges (fun _ => 3)).entries m) :
    64^m ≤ Fintype.card J * 48^n := by
  obtain ⟨p,proper,price⟩ := triangle_choice n
  have upper := supply_count edges (fun _ => 6) 0 n p proper f
  rw [eq] at upper
  exact ((triangle_rank m).2 upper).trans (Nat.mul_le_mul_left _ price)

/-- Even the copy budget at exponent 3 rules out exact equality for
every positive power, independently of the height of the local maps. -/
theorem triangle_exact_obstruction (hn : 0 < n)
    (f : Maps (Axis (target edges (fun _ => 3)).axis n)
      (Axis (supply edges (fun _ => 6) 0).axis n) J)
    (budget : Fintype.card J ^ 3 ≤ 2 ^ n) :
    run f (power (supply edges (fun _ => 6) 0).entries n) ≠
      power (target edges (fun _ => 3)).entries n := by
  intro eq
  have bad : ((64:ℕ)^3)^n ≤ (2 * 48^3)^n := by
    calc
      _ = ((64:ℕ)^n)^3 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (Fintype.card J * 48^n)^3 := Nat.pow_le_pow_left (triangle_exact_cost f eq) _
      _ = Fintype.card J ^ 3 * (48^3)^n := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul]
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ budget
  exact (not_le_of_gt (Nat.pow_lt_pow_left (by norm_num : 2 * 48^3 < 64^3) hn.ne')) bad

#print axioms triangle_exact_cost
#print axioms triangle_exact_obstruction
end ATG.Slices
