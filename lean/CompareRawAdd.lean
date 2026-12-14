import CompareRawMaps

/-! Tests of direct sums and of arbitrary finite families of copies.
Disjoint injections produce sums of test values, including at empty axes. -/
namespace ATG.Ordinary.Raw
open ATG.ModOrder Finset
open scoped Classical

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem test_scatter (X : Raw ι K) {B : ι → Type} [∀ i, Fintype (B i)]
    (e : ∀ i, X.axis i → B i) (f : ∀ i, B i → K) :
    (∑ z, X.scatter e z * ∏ i, f i (z i)) = X.test (fun i x => f i (e i x)) := by
  unfold scatter test
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (fun i => e i (x i))]
  · simp
  · intro z _ ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    rw [prod_eq_zero (mem_univ i) (if_neg hi), mul_zero, zero_mul]
  · simp

theorem test_zero (f : ∀ i, (0 : Raw ι K).axis i → K) :
    (0 : Raw ι K).test f = 0 := by
  apply sum_eq_zero
  intro x _
  exact zero_mul _

theorem test_add (X Y : Raw ι K) (f : ∀ i, (X+Y).axis i → K) :
    (X+Y).test f =
      X.test (fun i x => f i (Sum.inl x)) + Y.test (fun i y => f i (Sum.inr y)) := by
  change (∑ z : Key (X+Y).axis, (X.scatter (fun _ => Sum.inl) z +
    Y.scatter (fun _ => Sum.inr) z) * ∏ i, f i (z i)) = _
  simp only [add_mul, sum_add_distrib]
  rw [test_scatter, test_scatter]

theorem test_copies (X : Raw ι K) (J : Type) [Fintype J]
    (f : ∀ i, (X.copies J).axis i → K) :
    (X.copies J).test f = ∑ j, X.test (fun i x => f i (j,x)) := by
  change (∑ z : Key (X.copies J).axis, (∑ j : J, X.scatter (fun _ a => (j,a)) z) *
    ∏ i, f i (z i)) = _
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => test_scatter X (fun _ a => (j,a)) f)

theorem Res.both_of_test {X Y : Raw ι K} (e : ∀ i, X.axis i ≃ Y.axis i)
    (h : ∀ f, X.test f = Y.test (fun i y => f i ((e i).symm y))) :
    Res X Y ∧ Res Y X := by
  refine ⟨Res.of_test e h, Res.of_test (fun i => (e i).symm) ?_⟩
  intro f
  rw [h]
  simp

theorem add_comm_res (X Y : Raw ι K) : Res (X+Y) (Y+X) := by
  apply Res.of_test (fun i => Equiv.sumComm (X.axis i) (Y.axis i))
  intro f
  rw [test_add, test_add]
  exact add_comm _ _

theorem add_assoc_res (X Y Z : Raw ι K) :
    Res ((X+Y)+Z) (X+(Y+Z)) ∧ Res (X+(Y+Z)) ((X+Y)+Z) := by
  apply Res.both_of_test (fun i => Equiv.sumAssoc (X.axis i) (Y.axis i) (Z.axis i))
  intro f
  simp only [test_add, add_assoc]
  rfl

theorem add_zero_res (X : Raw ι K) :
    Res (X+0) X ∧ Res X (X+0) := by
  apply Res.both_of_test (fun i => Equiv.sumEmpty (X.axis i) Empty)
  intro f
  rw [test_add, test_zero, add_zero]
  rfl

theorem Res.scatter_left {X Y : Raw ι K} (h : Res X Y) {B : ι → Type}
    [∀ i, Fintype (B i)] (e : ∀ i, X.axis i → B i) :
    Res (ofData (X.scatter e)) Y :=
  Res.trans ⟨fun i z a => if z = e i a then 1 else 0, fun _ => rfl⟩ h

theorem Res.add {X Y Z W : Raw ι K} (h : Res X Y) (g : Res Z W) :
    Res (X+Z) (Y+W) := by
  obtain ⟨F, hf⟩ := h.scatter_left (B := (X+Z).axis) (fun _ => Sum.inl)
  obtain ⟨G, hg⟩ := g.scatter_left (B := (X+Z).axis) (fun _ => Sum.inr)
  refine ⟨fun i x => Sum.elim (F i x) (G i x), fun x => ?_⟩
  rw [test_add]
  exact congrArg₂ (· + ·) (hf x) (hg x)

#print axioms test_scatter
#print axioms test_zero
#print axioms test_add
#print axioms test_copies
#print axioms Res.both_of_test
#print axioms add_comm_res
#print axioms add_assoc_res
#print axioms add_zero_res
#print axioms Res.scatter_left
#print axioms Res.add
end ATG.Ordinary.Raw
