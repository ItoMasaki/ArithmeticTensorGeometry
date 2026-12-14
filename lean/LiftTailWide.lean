import LiftBudgetGate

/-! For sufficiently many histories the dense restriction fits directly.
Every slot receives at most one copy, and reduction modulo 2^M bounds
the required height independently of the size of the integer entries. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {Y : Tensor B} {b g M H₀ : ℕ}

theorem wide (unit : ∃ y, Y y = 1) (size : Fintype.card (Key A) ≤ 2+2*g)
    (hm : M ≤ H₀*b) (f : Out A b → ℤ) :
    ∃ V : Slots b g H₀ → Out A b → ℝ, (∀ j, Rep (power Y b) (V j) 1 (H₀*b)) ∧
      ∀ x, ∃ z : ℤ, (f x : ℝ) = (2 : ℝ)^M * z + ∑ j, V j x := by
  classical
  let U : Out A b → ℝ := fun x => (↑(f x % (2:ℤ)^M) : ℝ)
  have mag (x : Out A b) : ‖U x‖ ≤ 2^(H₀*b) := by
    have pos : (0:ℤ) < 2^M := by positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ U x by
      unfold U
      exact_mod_cast Int.emod_nonneg (f x) pos.ne')]
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
    unfold U
    exact_mod_cast (Int.emod_lt_of_pos (f x) pos).le
  obtain ⟨y,hy⟩ := unit
  have one : ∃ u, power Y b u = 1 := ⟨fun i _ => y i,by simp [power,hy]⟩
  obtain ⟨J,inst,F,count,bound,eq⟩ := Rep.dense one mag
  have space : Fintype.card J ≤ Fintype.card (Slots b g H₀) := by
    have cnt : Fintype.card (Out A b) = (Fintype.card (Key A))^b := by
      simp only [Out,Key,Axis,Fintype.card_pi,Fintype.card_fun,Fintype.card_fin,prod_pow,prod_const,card_univ]
    have plan : Nonempty (ExponentPlan b H₀) := ⟨⟨fun _ => 0,by simp⟩⟩
    rw [Fintype.card_prod]
    exact count.trans (cnt.le.trans ((Nat.pow_le_pow_left size _).trans
      ((history_space _ _).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le space
  let W := fun j : J => runK (J := Unit) (fun i _ => F i j) (power Y b)
  let V : Slots b g H₀ → Out A b → ℝ := Function.extend e W 0
  have outside (j) (hj : j ∉ Set.range e) : V j = 0 := Function.extend_apply' _ _ j hj
  have inside (i) : V (e i) = W i := e.injective.extend_apply _ _ _
  refine ⟨V,fun j => ?_,fun x => ?_⟩
  · by_cases inRange : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := inRange
      rw [inside]
      exact ⟨Unit,inferInstance,fun k _ => F k i,by simp,fun k _ => bound k i,rfl⟩
    rw [outside j inRange]
    exact ⟨Empty,inferInstance,fun _ _ _ _ => 0,by simp,by simp,by funext x; simp [runK]⟩
  · have total : ∑ j, W j x = ∑ j, V j x := by
      apply Fintype.sum_of_injective e e.injective
      · intro j hj
        rw [outside j hj]
        rfl
      · intro i
        rw [inside]
    have sumU : ∑ j, W j x = U x := by
      rw [← eq]
      simp [W,runK]
    refine ⟨f x / (2:ℤ)^M,?_⟩
    rw [← total,sumU]
    unfold U
    exact_mod_cast (Int.ediv_add_emod (f x) ((2:ℤ)^M)).symm

#print axioms wide
end ATG.Shared.Budgeted
