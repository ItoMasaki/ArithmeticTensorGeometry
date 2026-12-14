import LiftBudgetCount
import LiftHistory

/-! Enough slots for the actual trace list, counting multiplicities.
Slot indices are used as finite storage, not as semantic decoders. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.Radix ATG.Lift Finset Filter
variable {b g H q M : ℕ}

theorem history_space (b g : ℕ) :
    (2+2*g)^b ≤ Fintype.card (History b g) := by
  let pack : (Fin b → Fin (g+1) × Bool) → History b g := fun f =>
    { groups := fun j => univ.filter fun i => (f i).1 = j
      fresh := by
        intro j _ k _ ne
        exact disjoint_left.mpr fun i hi hi' => ne
          ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2)
      viaZ := ∅
      used := by simp
      pending := univ.filter fun i => (f i).2 }
  have inj : Function.Injective pack := by
    intro f h eq
    funext i
    apply Prod.ext
    · have mem : i ∈ (pack f).groups (f i).1 := by simp [pack]
      rw [eq] at mem
      exact (mem_filter.mp mem).2.symm
    · have test : (f i).2 = true ↔ (h i).2 = true := by
        simpa [pack] using (show i ∈ (pack f).pending ↔ i ∈ (pack h).pending by rw [eq])
      exact Bool.eq_iff_iff.mpr test
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin,
    show (g+1)*2 = 2+2*g by omega] at le
  exact le

theorem survivor_slots (hq : 0 < q) (hm : M ≤ H*b) :
    (survivors (Fin b) M q).card ≤ Fintype.card (ExponentPlan b H) := by
  let code : ↥(survivors (Fin b) M q) → ExponentPlan b H := fun p =>
    ⟨fun i => place q (p.val i), (le_of_lt (mem_filter.mp p.property).2).trans hm⟩
  have inj : Function.Injective code := by
    intro p r he
    apply Subtype.ext
    funext i
    have h := congrFun (congrArg ExponentPlan.val he) i
    change place q (p.val i) = place q (r.val i) at h
    apply Fin.ext
    unfold place at h
    split_ifs at h <;> omega
  simpa using Fintype.card_le_of_injective code inj


abbrev Slots (b g H : ℕ) := ExponentPlan b H × History b g

theorem slots {P : Type} [Fintype P] (S : Schedule P) (g : ℕ)
    (hq : 0 < q) (hm : S.M ≤ H*b) :
    (S.histories (Fin b) q g).length ≤
      Fintype.card (Slots b g H) * (1+Fintype.card P)^(g+1) := by
  rw [Schedule.histories,gather_length]
  refine le_trans (sum_le_sum (g := fun _ => (2+2*g)^b * (1+Fintype.card P)^(g+1))
    (fun p _ => ?_)) ?_
  · rw [List.length_map]
    exact (S.initial_count _ _ _).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by simpa using card_le_univ (activePos p)ᶜ)))
  · rw [sum_const,smul_eq_mul,← mul_assoc,Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (survivor_slots hq hm) (history_space _ _))

theorem polynomial (g n F : ℕ) :
    ∀ᶠ b : ℕ in atTop, (1+(F*b)^n)^(g+1) ≤ 2^b := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt (n*(g+1))
    (show (1 : ℝ) < 2 by norm_num)).const_mul (((1+F^n : ℕ)^(g+1)) : ℝ)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 1] with b hb pos
  rw [← mul_div_assoc] at hb
  have h := (div_lt_one (show (0 : ℝ) < 2^b by positivity)).mp hb
  have est : (1+F^n)^(g+1) * b^(n*(g+1)) ≤ 2^b := by exact_mod_cast h.le
  rw [pow_mul,← mul_pow] at est
  apply le_trans _ est
  apply Nat.pow_le_pow_left
  rw [add_mul,one_mul,mul_pow]
  exact Nat.add_le_add_right (Nat.one_le_pow _ _ pos) _

#print axioms slots
#print axioms polynomial
end ATG.Shared.Budgeted
