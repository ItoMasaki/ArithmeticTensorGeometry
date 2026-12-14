import ModOrder

/-! Exact dyadic restrictions give modular comparisons for every
accuracy. Tensoring a map uses one independent copy index per factor. -/
noncomputable section
namespace ATG.ModOrder
open Filter Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {J : Type} [Fintype J]

def liftMaps (f : Maps A B J) (n : ℕ) :
    Maps (Axis A n) (Axis B n) (Fin n → J) :=
  fun i j x y => ∏ k, f i (j k) (x k) (y k)

def transposeKeys (A : ι → Type) (n : ℕ) : Key (Axis A n) ≃ (Fin n → Key A) where
  toFun y k i := y i k
  invFun v i k := v k i
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ i, Fintype (A i)] in
theorem run_power (f : Maps A B J) (Y : Tensor B) (n : ℕ) :
    run (liftMaps f n) (power Y n) = power (run f Y) n := by
  funext x
  unfold power run liftMaps
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (transposeKeys B n)
  intro y
  rw [Finset.prod_comm,prod_mul_distrib]
  rfl

#print axioms run_power


omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [Fintype J] in
theorem Bounded.liftMaps {h : ℕ} {f : Maps A B J} (hf : Bounded h f) (n : ℕ) :
    Bounded (h*n) (ATG.ModOrder.liftMaps f n) := by
  intro i j x y
  have p := Height.prod fun k : Fin n => hf i (j k) (x k) (y k)
  rw [Fintype.card_fin,Nat.mul_comm] at p
  exact p

omit [∀ i, Fintype (A i)] in
theorem test_of_exact {X : Tensor A} {Y : Tensor B} {h : ℕ} {f : Maps A B J}
    {r : ℕ} (count : Fintype.card J ^ r ≤ 2) (hf : Bounded h f)
    (eq : run f Y = X) (c n : ℕ) :
    Test X Y r c h n := by
  refine ⟨Fin n → J, inferInstance, liftMaps f n, ?_, hf.liftMaps n, ?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin,← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left count n
  · rw [run_power,eq]
    intro x
    exact ⟨0,0,High.zero _,Low.zero _,by simp⟩

omit [∀ i, Fintype (A i)] in
theorem Rel.of_exact {X : Tensor A} {Y : Tensor B} {h : ℕ} {f : Maps A B Unit}
    (hx : Dyadic X) (hy : Dyadic Y) (hf : Bounded h f) (eq : run f Y = X) :
    Rel X Y := by
  refine ⟨hx,hy,fun r _ c _ => ⟨h, Eventually.of_forall fun n => ?_⟩⟩
  exact test_of_exact (by simp) hf eq c n

open scoped Classical in
def identity (A : ι → Type) : Maps A A Unit :=
  fun _ _ x y => if x = y then 1 else 0

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
theorem bounded_identity (A : ι → Type) : Bounded 0 (identity A) := by
  intro i j x y
  unfold identity
  split
  · exact Height.one _
  · exact Height.zero _

theorem run_identity (X : Tensor A) : run (identity A) X = X := by
  classical
  funext x
  unfold run
  rw [Fintype.sum_unique, sum_eq_single x]
  · simp [identity]
  · intro y _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm ne)
    rw [prod_eq_zero (mem_univ i) (show identity A i default (x i) (y i) = 0 from if_neg hi),
        zero_mul]
  · simp

theorem Rel.refl {X : Tensor A} (hx : Dyadic X) : Rel X X :=
  Rel.of_exact hx hx (bounded_identity A) (run_identity X)

omit [∀ i, Fintype (A i)] in
/-- Bounded local maps preserve dyadic coefficients. This holds even
with multiple copies and does not require target finiteness. -/
theorem dyadic_run {Y : Tensor B} {h : ℕ} {f : Maps A B J} (hy : Dyadic Y) (hf : Bounded h f) :
    Dyadic (run f Y) := by
  obtain ⟨k, ky⟩ := hy
  refine ⟨Fintype.card ι * h + k + Fintype.card (Key B) + Fintype.card J, fun x => ?_⟩
  exact Height.sum Nat.lt_two_pow_self.le fun j =>
    Height.sum Nat.lt_two_pow_self.le fun y =>
      (Height.prod fun i => hf i j (x i) (y i)).mul (ky y)

omit [∀ i, Fintype (A i)] in
theorem Rel.of_bounded {Y : Tensor B} {h : ℕ} {f : Maps A B Unit}
    (hy : Dyadic Y) (hf : Bounded h f) : Rel (run f Y) Y :=
  Rel.of_exact (dyadic_run hy hf) hy hf rfl

#print axioms Bounded.liftMaps
#print axioms test_of_exact
#print axioms Rel.of_exact
#print axioms run_identity
#print axioms Rel.refl
#print axioms dyadic_run
#print axioms Rel.of_bounded
end ATG.ModOrder
