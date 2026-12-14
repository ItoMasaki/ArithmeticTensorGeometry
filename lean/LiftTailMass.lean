import LiftBudgetPlane

/-! Charge the digit coefficient only for the positions in its own group.
The fixed cost per group is independent of the repetition count. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (B i)] {Y : Tensor B} {b : ℕ}

/-- The local integer plane uses at most 2^(l+|s|) copies of the
supply power on s. The two size parameters d and R are radix logarithms. -/
theorem Fits.mass {s : Finset (Fin b)} {f : Out A b → ℤ} {e : ℤ} {D l k d R : ℕ}
    (fit : Fits Y s D l k e f) (hd : 2 ≤ D) (card : Fintype.card (Key B) ≤ D^d)
    (supply : ∀ z, |(Y z : ℝ)| ≤ (D : ℝ)^R) (x : Out A b) :
    |(f x : ℝ)| ≤ (D : ℝ)^(l+D*Fintype.card ι+(1+d+R)*s.card) := by
  obtain ⟨U,⟨J,inst,F,size,bd,eq⟩,pickEq⟩ := fit.1
  have two : (2 : ℝ) ≤ D := by exact_mod_cast hd
  have nJ : (Fintype.card J : ℝ) ≤ (D : ℝ)^(l+s.card) := by
    exact_mod_cast size.trans (Nat.pow_le_pow_left hd _)
  have nB : (Fintype.card (Out B s.card) : ℝ) ≤ (D : ℝ)^(d*s.card) := by
    have nc : Fintype.card (Out B s.card) = Fintype.card (Key B)^s.card := by
      simp only [Out,Key,Axis,Fintype.card_pi,Fintype.card_fun,Fintype.card_fin,
        prod_pow,prod_const,card_univ]
    rw [nc,pow_mul]
    exact_mod_cast Nat.pow_le_pow_left card s.card
  have group (j : J) (z : Out B s.card) :
      |∏ i, F i j (pick s x i) (z i)| ≤ (D : ℝ)^(D*Fintype.card ι) := by
    rw [abs_prod,pow_mul]
    have bound := prod_le_prod (s := (univ : Finset ι))
      (f := fun i => |F i j (pick s x i) (z i)|) (g := fun _ => (D:ℝ)^D)
      (fun _ _ => abs_nonneg _) (fun i _ => by
        dsimp only
        rw [← Real.norm_eq_abs]
        exact (bd _ _ _ _).trans (pow_le_pow_left₀ (by norm_num) two _))
    simpa using bound
  have src (z : Out B s.card) : |(power Y s.card z : ℝ)| ≤ (D : ℝ)^(R*s.card) := by
    rw [power,Rat.cast_prod,abs_prod,pow_mul]
    have bound := prod_le_prod (s := (univ : Finset (Fin s.card)))
      (f := fun i => |(Y (fun a => z a i) : ℝ)|) (g := fun _ => (D:ℝ)^R)
      (fun _ _ => abs_nonneg _) (fun _ _ => supply _)
    simpa using bound
  dsimp only at pickEq
  rw [← pickEq x,← eq,runK]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let C := (D : ℝ)^(D*Fintype.card ι) * (D : ℝ)^(R*s.card)
  calc
    _ ≤ ∑ _ : J, ∑ _ : Out B s.card, C := by
      refine sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun z _ => ?_
      rw [abs_mul]
      exact mul_le_mul (group j z) (src z) (abs_nonneg _) (by positivity)
    _ ≤ (D : ℝ)^(l+s.card) * ((D : ℝ)^(d*s.card) * C) := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      have pos : 0 ≤ C := by unfold C; positivity
      exact mul_le_mul nJ (mul_le_mul_of_nonneg_right nB pos) (by positivity) (by positivity)
    _ = _ := by
      unfold C
      rw [← pow_add,← pow_add,← pow_add]
      congr 1
      ring

#print axioms Fits.mass
end ATG.Shared.Budgeted
