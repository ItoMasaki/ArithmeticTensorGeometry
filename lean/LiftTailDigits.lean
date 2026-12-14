import LiftTailMain
import LiftTailNoise
import LiftTailExpansion
import LiftDigits

/-! Instantiate the precision theorem at the denominator-dependent depth
of the mixed lift. The block threshold, modulus budget and precision
multiplier precede the choice of h, n and the comparison maps. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Precision ATG.Lift Filter

variable {ι I K : Type} [RCLike K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [DecidableEq I] [Nonempty I] {S : I → Finset ι}
    {D : ℕ}

theorem digit_construction (hd : 2 ≤ D) (even : 2 ∣ D) : DigitConstruction K S D := by
  classical
  intro t x k r c hr hc
  let A := (target S t).axis
  let B := (supply S x 0).axis
  let Y := (supply S x 0).entries
  let d := Nat.log 2 (Fintype.card (Key A))+1
  let e := Nat.log D (Fintype.card (Key B))+1
  have hp : 0 < d := Nat.succ_pos _
  have dim : Fintype.card (Key A)+1 ≤ 2^d := Nat.lt_pow_succ_log_self (by decide) _
  have card : Fintype.card (Key B) ≤ D^e :=
    (Nat.lt_pow_succ_log_self (show 1 < D by omega) _).le
  have bit (z : Key B) : Y z = 0 ∨ Y z = 1 := by
    simp only [Y,supply]
    split <;> simp
  have integral (z : Key B) : ∃ y : ℤ, Y z = y := by
    rcases bit z with h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
  have mass (z : Key B) : |(Y z : ℝ)| ≤ (D : ℝ)^0 := by
    rcases bit z with h|h <;> simp [h]
  let C := c+(k+2)
  let Q := precision r d e 0 c C
  refine ⟨1,c,Q,24*r,?_⟩
  intro n h hn U compare noise
  have pos : 0 < n := by omega
  have targetInt (u : Key (Axis A n)) : ∃ y : ℤ, power (target S t).entries n u = y := by
    rcases target_power_bit S t n u with z|z
    · exact ⟨0,by simp [z]⟩
    · exact ⟨1,by simp [z]⟩
  obtain ⟨X,N,Z,T,eq,split,grid,small,ident⟩ :=
    real_noise hd _ targetInt U noise
  rw [← eq] at compare
  obtain ⟨L,run⟩ := uniform_precision hd even (supply_unit S x 0) integral dim card mass
    hr hp hn X compare c
  refine ⟨L,?_⟩
  filter_upwards [run C,eventually_ge_atTop 1] with b plan hb
  let g := Branch.generations n h 1
  let w := Branch.ceilDiv b g
  have hg : 0 < g := by unfold g Branch.generations; omega
  have fuel : b ≤ g*w := by rw [mul_comm]; exact Branch.cover b hg
  have den : h*(w-1) ≤ c*n*b := by
    have le := (Branch.quarter pos hb (Branch.budget pos h 1).1 (r := w) rfl).1
    exact le.trans ((Nat.div_le_self _ _).trans
      (Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left n hc)))
  obtain ⟨a,V,size,rep,err⟩ := plan g N Z T w h (c*n*b) (Q*n) split grid small
    le_rfl fuel den le_rfl
  apply to_expansion pos V size rep
  intro u
  obtain ⟨z,hz⟩ := err u
  refine ⟨z,?_⟩
  have id : powK (fun v => (Z v : ℝ) + (D : ℝ)^(Q*n)*T v) b u =
      (power (power (target S t).entries n) b u : ℝ) := by
    rw [powK,power,Rat.cast_prod]
    exact Finset.prod_congr rfl fun _ _ => ident _
  rw [id] at hz
  refine hz.trans ?_
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2^(C*n*b))
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _)

#print axioms digit_construction
end ATG.Shared.Budgeted
