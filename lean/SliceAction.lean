import SliceTrace

/-! Coordinate projections on a dependent product of finite axes. -/
namespace ATG.Slices
open ATG.ModOrder Finset Function
open scoped Classical

variable {ι : Type} [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

theorem act_sub (i : ι) (P : Matrix (A i) (A i) ℝ) (X Y : Key A → ℝ) :
    act i P (X - Y) = act i P X - act i P Y := by
  funext x
  simp [act, mul_sub, sum_sub_distrib]

theorem act_zero (i : ι) (P : Matrix (A i) (A i) ℝ) :
    act i P (0 : Key A → ℝ) = 0 := by
  funext x
  simp [act]

theorem act_idem (i : ι) {P : Matrix (A i) (A i) ℝ}
    (hp : ∀ a b, (∑ c, P a c * P c b) = P a b) (X : Key A → ℝ) :
    act i P (act i P X) = act i P X := by
  funext x
  simp only [act, update_self, update_idem, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, hp]

theorem act_comm {i j : ι} (h : i ≠ j)
    (P : Matrix (A i) (A i) ℝ) (Q : Matrix (A j) (A j) ℝ) (X : Key A → ℝ) :
    act i P (act j Q X) = act j Q (act i P X) := by
  funext x
  simp only [act, update_of_ne h, update_of_ne h.symm, update_comm h, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Fintype ι]

theorem pairing_sub_left (X Y Z : Key A → ℝ) :
    pairing (X - Y) Z = pairing X Z - pairing Y Z := by
  simp [pairing, sub_mul, sum_sub_distrib]

theorem pairing_sub_right (X Y Z : Key A → ℝ) :
    pairing Z (X - Y) = pairing Z X - pairing Z Y := by
  simp [pairing, mul_sub, sum_sub_distrib]

theorem act_adjoint (i : ι) {P : Matrix (A i) (A i) ℝ}
    (hp : ∀ a b, P a b = P b a) (X Y : Key A → ℝ) :
    pairing X (act i P Y) = pairing (act i P X) Y := by
  let swap : Key A × A i → Key A × A i := fun z => (update z.1 i z.2, z.1 i)
  have inv : Involutive swap := by
    rintro ⟨x,a⟩
    simp [swap]
  let f := fun z : Key A × A i => X z.1 * (P (z.1 i) z.2 * Y (update z.1 i z.2))
  let g := fun z : Key A × A i => P (z.1 i) z.2 * X (update z.1 i z.2) * Y z.1
  have he : (∑ z, f z) = ∑ z, g z := by
    refine Fintype.sum_equiv (inv.toPerm swap) f g ?_
    rintro ⟨x,a⟩
    change f (x,a) = g (swap (x,a))
    simp only [f, g, swap, update_self, update_idem, update_eq_self]
    rw [hp a (x i)]
    ring
  simpa only [f, g, Fintype.sum_prod_type, pairing, act, sum_mul, mul_sum] using he

#print axioms act_adjoint
#print axioms act_comm

end ATG.Slices
