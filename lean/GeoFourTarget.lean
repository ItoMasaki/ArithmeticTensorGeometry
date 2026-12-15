import GeoFourPrice

/-! The finite loss is linear in the power. It disappears under
modular comparison, at the original scale and with no change in the
selector price. Only the replacement of cuts needs a hypothesis. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Filter Real

variable {I A : Type} [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A]
    {P : Cuts (Fin 4)} {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ}

theorem four_choice_quote (choice : P.FourChoice T t S x)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k := by
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with zero|hp
  · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  let D := 4 * ∑ a, t a
  let B := (supply S x k).axis
  let b := ∑ i, Fintype.card (B i)
  apply (div_le_div_iff_of_pos_right hp).mp
  apply (rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
  apply growth_real (by positivity)
  intro r hr
  obtain ⟨K,tests⟩ := rel.2.2 r hr (D+D+1) (by omega)
  refine ⟨2*(4*K+b+D)+D,?_⟩
  filter_upwards [tests,eventually_gt_atTop 0] with n test hn
  obtain ⟨J,_,f,count,bound,acc⟩ := test
  have tiny : D*n+D*n < (D+D+1)*n := by rw [add_mul,add_mul,one_mul]; omega
  have price := Cuts.four_finite_price choice hp f bound (key_size B n) acc
    (le_of_eq (mul_assoc 4 (∑ a, t a) n).symm) tiny
  refine ⟨Fintype.card J,count,price.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))⟩
  change fourLoss (4*(K*n) + b*n) (D*n) ≤ 4*(2 + (2*(4*K+b+D)+D)*n)
  rw [fourLoss,add_mul,mul_assoc 2,add_mul,add_mul,mul_assoc 4 K n]
  omega

/-- Arbitrary supports on both sides. The singleton weights may all
be positive alongside the balanced direction, in either orientation. -/
theorem four_quote (P : Cuts (Fin 4)) (one : P.OneBalanced)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k :=
  four_choice_quote (one.choice T t S x) rel

/-- All seven directions are allowed. The restriction concerns only
positive-bit branches of the supply, never the demand. -/
theorem four_quote_no_pair (P : Cuts (Fin 4)) (no : ∀ i, x i ≠ 0 → (S i).card ≠ 2)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k :=
  four_choice_quote (P.choice_of_no_pair T t no) rel

variable [DecidableEq I]

theorem four_target (P : Cuts (Fin 4)) (S : I → Finset (Fin 4)) (one : P.OneBalanced) :
    P.TargetTest S :=
  fun _ _ _ rel => four_quote P one rel

theorem four_target_no_pair (P : Cuts (Fin 4)) (S : I → Finset (Fin 4))
    (no : ∀ i, (S i).card ≠ 2) : P.TargetTest S :=
  fun _ _ _ rel => four_quote_no_pair P (fun i _ => no i) rel

theorem four_flat_iff_supply (P : Cuts (Fin 4)) (S : I → Finset (Fin 4))
    (good : P.OneBalanced ∨ ∀ i, (S i).card ≠ 2) (hp : 0 < width P.w univ) :
    (∃ F : Flat S (fun i => width P.w (S i)) (width P.w univ), F.scale = width P.w univ) ↔
      P.SupplyTest S := by
  have test := good.elim (four_target P S) (four_target_no_pair P S)
  rw [Cuts.flat_iff hp,and_iff_right test]

#print axioms four_choice_quote
#print axioms four_quote
#print axioms four_quote_no_pair
#print axioms four_target
#print axioms four_target_no_pair
#print axioms four_flat_iff_supply
end ATG.Geo
