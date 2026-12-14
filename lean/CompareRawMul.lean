import CompareRawMaps

/-! Restriction is compatible with grouped tensor products. Grouping
pairs of indices at each site preserves the scalar contractions. -/
namespace ATG.Ordinary.Raw
open ATG.ModOrder Finset

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

private def mulKeys (X Y : Raw ι K) :
    Key Y.axis × Key X.axis ≃ Key (X*Y).axis where
  toFun z i := (z.2 i, z.1 i)
  invFun z := (fun i => (z i).2, fun i => (z i).1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem test_mul (X Y : Raw ι K) (f : ∀ i, (X*Y).axis i → K) :
    (X*Y).test f = ∑ y, Y.entry y * X.test (fun i x => f i (x,y i)) := by
  unfold test
  rw [← (mulKeys X Y).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  exact mul_right_comm _ _ _ |>.trans (by rw [mul_comm]; rfl)

/-- With a product of local forms the contraction factors. -/
theorem test_mul_pure (X Y : Raw ι K) (f : ∀ i, X.axis i → K) (g : ∀ i, Y.axis i → K) :
    (X*Y).test (fun i z => f i z.1 * g i z.2) = X.test f * Y.test g := by
  rw [test_mul,mul_comm]
  unfold test
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  ring

theorem Res.mul {X Y Z W : Raw ι K} (h : X.Res Y) (g : Z.Res W) :
    (X*Z).Res (Y*W) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨e,he⟩ := g
  refine ⟨fun i x y => f i x.1 y.1 * e i x.2 y.2,fun x => ?_⟩
  change X.entry (fun i => (x i).1) * Z.entry (fun i => (x i).2) = _
  rw [hf,he]
  exact (test_mul_pure _ _ _ _).symm

theorem mul_comm_res (X Y : Raw ι K) : (X*Y).Res (Y*X) :=
  Res.of_equiv (fun _ => Equiv.prodComm _ _) (fun _ => mul_comm _ _)

theorem mul_assoc_res (X Y Z : Raw ι K) :
    ((X*Y)*Z).Res (X*(Y*Z)) ∧ (X*(Y*Z)).Res ((X*Y)*Z) :=
  ⟨Res.of_equiv (fun _ => Equiv.prodAssoc _ _ _) (fun _ => mul_assoc _ _ _),
   Res.of_equiv (fun _ => (Equiv.prodAssoc _ _ _).symm) (fun _ => (mul_assoc _ _ _).symm)⟩

theorem mul_one_res (X : Raw ι K) : (X*1).Res X ∧ X.Res (X*1) :=
  ⟨Res.of_equiv (fun _ => Equiv.prodUnique _ Unit) (fun _ => mul_one _),
   Res.of_equiv (fun _ => (Equiv.prodUnique _ Unit).symm) (fun _ => (mul_one _).symm)⟩

theorem mul_zero_res (X : Raw ι K) : (X*0).Res 0 ∧ Res 0 (X*0) :=
  ⟨Res.of_equiv (fun _ => Equiv.prodEmpty _) (fun _ => mul_zero _),
   Res.of_equiv (fun _ => (Equiv.prodEmpty _).symm) (fun _ => (mul_zero _).symm)⟩

#print axioms test_mul
#print axioms test_mul_pure
#print axioms Res.mul
#print axioms mul_comm_res
#print axioms mul_assoc_res
#print axioms mul_one_res
#print axioms mul_zero_res
end ATG.Ordinary.Raw
