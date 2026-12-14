import CompareRaw

/-! Single-copy restrictions of coordinate tensors. Testing by coordinate
functionals recovers each entry. Contracting successive local maps gives
one local map at each site, without enlarging the tensor dimensions. -/
namespace ATG.Ordinary.Raw
open ATG.ModOrder Finset

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
    {X Y Z : Raw ι K}

theorem test_delta (X : Raw ι K) [∀ i, DecidableEq (X.axis i)] (x : Key X.axis) :
    X.test (fun i y => if x i = y then 1 else 0) = X.entry x := by
  classical
  unfold test
  rw [sum_eq_single x]
  · simp
  · intro y _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm ne)
    rw [prod_eq_zero (mem_univ i) (if_neg hi),mul_zero]
  · simp

theorem Res.of_select (e : ∀ i, X.axis i → Y.axis i)
    (h : ∀ x, X.entry x = Y.entry (fun i => e i (x i))) : X.Res Y := by
  classical
  refine ⟨fun i x y => if e i x = y then 1 else 0,fun x => ?_⟩
  exact (h x).trans (Y.test_delta (fun i => e i (x i))).symm

theorem Res.refl (X : Raw ι K) : X.Res X :=
  Res.of_select (fun _ x => x) (fun _ => rfl)

theorem Res.trans (xy : X.Res Y) (yz : Y.Res Z) : X.Res Z := by
  obtain ⟨f,hf⟩ := xy
  obtain ⟨g,hg⟩ := yz
  refine ⟨fun i x z => ∑ y, g i y z * f i x y,fun x => ?_⟩
  rw [hf]
  simp only [test,hg,sum_mul,Fintype.prod_sum,prod_mul_distrib,mul_sum,mul_assoc]
  exact sum_comm

theorem Res.of_equiv (e : ∀ i, X.axis i ≃ Y.axis i)
    (h : ∀ x, X.entry x = Y.entry (fun i => e i (x i))) : X.Res Y :=
  Res.of_select (fun i => e i) h

theorem Res.of_test (e : ∀ i, X.axis i ≃ Y.axis i)
    (h : ∀ f, X.test f = Y.test (fun i y => f i ((e i).symm y))) : X.Res Y := by
  classical
  refine ⟨fun i x y => if x = (e i).symm y then 1 else 0,fun x => ?_⟩
  exact (X.test_delta x).symm.trans (h _)

#print axioms test_delta
#print axioms Res.of_select
#print axioms Res.refl
#print axioms Res.trans
#print axioms Res.of_equiv
#print axioms Res.of_test
end ATG.Ordinary.Raw
