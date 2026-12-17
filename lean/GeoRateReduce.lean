import PrecisionBudgetNormalize

/-! Packing duplicate demand labels and identifying duplicate supply
branches. Only the latter needs extra selector bits, bounded by the
binary length of the largest fiber, independently of all capacities. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder ATG.Lift Finset

variable {ι I A : Type} [Fintype I] [DecidableEq A]

/-- The demand on a support is the sum of the bits on its copies. -/
def packedDemand (f : I → A) (t : I → ℕ) (a : A) : ℕ :=
  ∑ p : {p // f p = a}, t p.1

variable [Fintype A]

theorem packedDemand_cost (f : I → A) (t : I → ℕ) (w : A → ℝ) :
    demandCost w (packedDemand f t) = demandCost (w ∘ f) t := by
  simp only [demandCost,Function.comp_apply]
  rw [← Fintype.sum_fiberwise f (fun i => (t i : ℝ) * w (f i))]
  refine sum_congr rfl fun a _ => ?_
  rw [packedDemand,Nat.cast_sum,sum_mul]
  exact sum_congr rfl fun i _ => by rw [i.property]

variable [Fintype ι] [DecidableEq ι] (S : A → Finset ι) (f : I → A)

theorem target_packed [DecidableEq I] (t : I → ℕ) :
    target S (packedDemand f t) ≤ target (S ∘ f) t := by
  classical
  let e (a : A) : Fin (2^packedDemand f t a) ≃ ((i : {i // f i = a}) → Fin (2^t i.1)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin,Fintype.card_pi,prod_pow_eq_pow_sum,packedDemand])
  apply Rel.reindex (target (S ∘ f) t).dyadic
    (fun _ u i hi => e (f i) (u (f i) hi) ⟨i,rfl⟩)
  intro y
  simp only [target,labels]
  apply if_congr _ rfl rfl
  constructor
  · intro agree p i j hi hj
    exact congrArg (fun v => e (f p) v ⟨p,rfl⟩) (agree (f p) i j hi hj)
  intro agree a i j hi hj
  apply (e a).injective
  funext z
  rcases z with ⟨p,hp⟩
  change f p = a at hp
  subst a
  exact agree p i j hi hj

variable {l : ℕ} (tag : I → Fin (2^l))
    (sep : ∀ p q, f p = f q → tag p = tag q → p = q)

private def sendTag (x : A → ℕ) (k : ℕ)
    (e : Fin (2^k) × Fin (2^l) ≃ Fin (2^(k+l))) (i : ι)
    (u : SupplyAxis (S ∘ f) (x ∘ f) k i) : SupplyAxis S x (k+l) i :=
  (e (u.1,tag u.2.1),⟨f u.2.1,u.2.2⟩)

include sep in
omit [Fintype I] [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι] in
private theorem sendTag_injective (x : A → ℕ) (k : ℕ)
    (e : Fin (2^k) × Fin (2^l) ≃ Fin (2^(k+l))) (i : ι) :
    Function.Injective (sendTag S f tag x k e i) := by
  rintro ⟨j,p,u⟩ ⟨j',p',u'⟩ h
  have same : (j,tag p) = (j',tag p') := e.injective (congrArg Prod.fst h)
  have eq : f p = f p' := congrArg (fun v => v.2.1) h
  obtain rfl := sep p p' eq (congrArg Prod.snd same)
  have js : j = j' := congrArg Prod.fst same
  exact Prod.ext js (congrArg (Sigma.mk p)
    (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2))

include sep in
omit [DecidableEq A] in
theorem supply_packed [Nonempty ι] (x : A → ℕ) (k : ℕ) :
    supply (S ∘ f) (x ∘ f) k ≤ supply S x (k+l) := by
  classical
  let e : Fin (2^k) × Fin (2^l) ≃ Fin (2^(k+l)) :=
    Fintype.equivOfCardEq (by simp [pow_add])
  apply Rel.reindex (supply S x (k+l)).dyadic (sendTag S f tag x k e)
  intro y
  rw [supply_entry,supply_entry]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨j,p,v,hy⟩
    exact ⟨e (j,tag p),f p,v,fun i => congrArg (sendTag S f tag x k e i) (hy i)⟩
  rintro ⟨j,a,v,hy⟩
  obtain ⟨o⟩ := ‹Nonempty ι›
  have hs : e ((y o).1,tag (y o).2.1) = j := congrArg Prod.fst (hy o)
  have ha : f (y o).2.1 = a := congrArg (fun u => u.2.1) (hy o)
  subst a
  refine ⟨(y o).1,(y o).2.1,v,fun i => ?_⟩
  apply sendTag_injective S f tag sep x k e i
  dsimp only at hy
  rw [hy i]
  simp only [sendTag,hs]
  rfl

#print axioms packedDemand_cost
#print axioms target_packed
#print axioms supply_packed
end ATG.Precision
