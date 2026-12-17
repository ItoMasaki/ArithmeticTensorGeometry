import LiftSelector
import PrecisionBudget

/-! Modular spectral points on dyadic tensors. The point laws refer to
arbitrary finite tensor products and direct sums. Label and supply
identities are then consequences of their concrete coordinates. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder ATG.Lift Finset
open scoped Classical

variable {ι I : Type}

/-- A single shared diagonal of m binary letters. -/
def diag (s : Finset ι) (m : ℕ) : Based ι where
  axis i := i ∈ s → Fin (2^m)
  finite _ := inferInstance
  entries z := if ∃ v : Fin (2^m), ∀ i hi, z i hi = v then 1 else 0
  dyadic := by
    refine ⟨0,fun z => ?_⟩
    dsimp only
    split
    · exact Height.one _
    · exact Height.zero _

theorem diag_entry (s : Finset ι) (m : ℕ) (z : Key (diag s m).axis) :
    (diag s m).entries z =
      if ∀ i j (hi : i ∈ s) (hj : j ∈ s), z i hi = z j hj then 1 else 0 := by
  change (if ∃ v : Fin (2^m), ∀ i hi, z i hi = v then (1:ℚ) else 0) = _
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨v,h⟩ i j hi hj
    exact (h i hi).trans (h j hj).symm
  intro eq
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    exact ⟨z i hi,fun j hj => eq j i hj hi⟩
  exact ⟨⟨0,by positivity⟩,fun i hi => (hs ⟨i,hi⟩).elim⟩

/-- The tensor product of a finite indexed family of dyadic tensors. -/
def pointProd [Fintype I] (X : I → Based ι) : Based ι where
  axis i := ∀ p, (X p).axis i
  finite _ := inferInstance
  entries z := ∏ p, (X p).entries (fun i => z i p)
  dyadic := by
    choose h hh using fun p => (X p).dyadic
    refine ⟨Fintype.card I * univ.sup h,fun z => ?_⟩
    exact Height.prod (fun p => (hh p (fun i => z i p)).mono (le_sup (mem_univ p)))

/-- A direct sum entry uses the unique branch consistent across all
sites and vanishes when their tags differ. -/
def pointSum [Fintype I] [Nonempty ι] (X : I → Based ι) : Based ι where
  axis i := Σ p, (X p).axis i
  finite _ := inferInstance
  entries z := if h : ∃ u : Σ p, Key (X p).axis, ∀ i, z i = ⟨u.1,u.2 i⟩ then
      (X h.choose.1).entries h.choose.2 else 0
  dyadic := by
    choose h hh using fun p => (X p).dyadic
    refine ⟨univ.sup h,fun z => ?_⟩
    dsimp only
    split
    · exact (hh _ _).mono (le_sup (mem_univ _))
    · exact Height.zero _

structure ModularPoint (ι : Type) [Fintype ι] [DecidableEq ι] where
  Φ : Based ι → ℝ
  mono : Monotone Φ
  product : ∀ {J : Type} [Fintype J] (X : J → Based ι), Φ (pointProd X) = ∏ p, Φ (X p)
  sum : ∀ [Nonempty ι] {J : Type} [Fintype J] (X : J → Based ι), Φ (pointSum X) = ∑ p, Φ (X p)

private def HasBranch [Fintype I] [Nonempty ι] (S : I → Finset ι) (x : I → ℕ)
    (z : Key (pointSum (fun p => diag (S p) (x p))).axis) : Prop :=
  ∃ p, ∃ v : Fin (2^x p), ∀ i, z i = ⟨p,fun _ => v⟩

private theorem sum_entry [Nonempty ι] [Fintype I] (S : I → Finset ι) (x : I → ℕ)
    (z : Key (pointSum (fun p => diag (S p) (x p))).axis) :
    (pointSum (fun p => diag (S p) (x p))).entries z =
      if HasBranch S x z then 1 else 0 := by
  unfold pointSum
  dsimp only
  split
  · rename_i ok
    obtain ⟨u,hu,eq⟩ := show ∃ u : Σ p, Key (diag (S p) (x p)).axis,
        (∀ i, z i = ⟨u.1,u.2 i⟩) ∧ ok.choose = u from ⟨ok.choose,ok.choose_spec,rfl⟩
    rw [eq]
    obtain ⟨p,y⟩ := u
    change (if ∃ v : Fin (2^x p), ∀ i hi, y i hi = v then (1:ℚ) else 0) = _
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨p,v,fun i => (hu i).trans (congrArg (Sigma.mk p) (funext (hv i)))⟩
    rintro ⟨q,v,hv⟩
    obtain ⟨o⟩ := ‹Nonempty ι›
    have same : p = q := congrArg Sigma.fst ((hu o).symm.trans (hv o))
    subst q
    exact ⟨v,fun i hi => congrFun (eq_of_heq (Sigma.mk.inj ((hu i).symm.trans (hv i))).2) hi⟩
  · rename_i no
    symm
    apply if_neg
    rintro ⟨p,v,h⟩
    exact no ⟨⟨p,fun _ _ => v⟩,h⟩

namespace ModularPoint
variable [Fintype ι] [DecidableEq ι] (P : ModularPoint ι)

theorem congr {X Y : Based ι} (e : ∀ i, X.axis i ≃ Y.axis i)
    (eq : ∀ u, X.entries u = Y.entries (fun i => e i (u i))) : P.Φ X = P.Φ Y := by
  refine le_antisymm (P.mono (Rel.reindex Y.dyadic (fun i => e i) eq)) ?_
  apply P.mono
  apply Rel.reindex X.dyadic (fun i => (e i).symm)
  intro z
  rw [eq]
  simp only [Equiv.apply_symm_apply]

theorem on_diag (s : Finset ι) (m : ℕ) : P.Φ (diag s m) = P.Φ (diag s 1) ^ m := by
  let c : Fin (2^m) ≃ (Fin m → Fin (2^1)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_fun])
  let X (_ : Fin m) := diag s 1
  let e (i : ι) : (diag s m).axis i ≃ (pointProd X).axis i :=
    { toFun := fun z j hi => c (z hi) j
      invFun := fun y hi => c.symm (fun j => y j hi)
      left_inv := by intro z; funext hi; exact c.symm_apply_apply _
      right_inv := by
        intro y
        funext j hi
        exact congrFun (c.apply_symm_apply (fun r => y r hi)) j }
  have eq : P.Φ (diag s m) = P.Φ (pointProd X) := by
    apply P.congr e
    intro u
    rw [diag_entry]
    change _ = ∏ j : Fin m, (diag s 1).entries (fun i => e i (u i) j)
    split
    · rename_i h
      refine (prod_eq_one fun j _ => ?_).symm
      rw [diag_entry]
      exact if_pos (fun i k hi hk => congrFun (congrArg c (h i k hi hk)) j)
    · rename_i h
      push_neg at h
      obtain ⟨i,j,hi,hj,ne⟩ := h
      obtain ⟨a,ha⟩ := Function.ne_iff.mp (c.injective.ne ne)
      refine (prod_eq_zero (mem_univ a) ?_).symm
      rw [diag_entry]
      exact if_neg (fun h => ha (h i j hi hj))
  rw [eq,P.product]
  simp [X]

variable [Fintype I]

theorem on_target [DecidableEq I] (S : I → Finset ι) (t : I → ℕ) :
    P.Φ (target S t) = ∏ p, P.Φ (diag (S p) (t p)) := by
  let X := fun p => diag (S p) (t p)
  rw [← P.product X]
  apply P.congr (X := target S t) (Y := pointProd X) (fun _ => Equiv.refl _)
  intro z
  change (if Agree S (fun p => 2^t p) z then (1:ℚ) else 0) =
    ∏ p, (diag (S p) (t p)).entries (fun i => z i p)
  split
  · rename_i h
    refine (prod_eq_one fun p _ => ?_).symm
    rw [diag_entry]
    exact if_pos (h p)
  · rename_i h
    obtain ⟨p,hp⟩ := not_forall.mp h
    refine (prod_eq_zero (mem_univ p) ?_).symm
    rw [diag_entry]
    exact if_neg hp

variable [Nonempty ι]

omit [Fintype ι] in
private theorem sum_supply_entry (S : I → Finset ι) (x : I → ℕ)
    (z : Key (supply S x 0).axis) :
    (supply S x 0).entries z =
      (pointSum (fun p => diag (S p) (x p))).entries (fun i => (z i).2) := by
  let y : Key (pointSum (fun p => diag (S p) (x p))).axis := fun i => (z i).2
  have equiv : UniformWord S x 0 z ↔
      HasBranch S x y := by
    constructor
    · rintro ⟨j,p,v,h⟩
      exact ⟨p,v,fun i => congrArg Prod.snd (h i)⟩
    rintro ⟨p,v,h⟩
    exact ⟨0,p,v,fun i => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (h i)⟩
  refine (supply_entry S x 0 z).trans (Eq.trans ?_ (sum_entry S x y).symm)
  exact if_congr equiv rfl rfl

theorem on_supply (S : I → Finset ι) (x : I → ℕ) :
    P.Φ (supply S x 0) = ∑ p, P.Φ (diag (S p) (x p)) := by
  let X := fun p => diag (S p) (x p)
  let e (i : ι) : (supply S x 0).axis i ≃ (pointSum X).axis i :=
    { toFun := Prod.snd
      invFun := fun v => (0,v)
      left_inv := fun _ => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl
      right_inv := fun _ => rfl }
  exact (P.congr (X := supply S x 0) (Y := pointSum X) e (sum_supply_entry S x)).trans (P.sum X)

#print axioms congr
#print axioms on_target
#print axioms on_diag
#print axioms on_supply
end ModularPoint
end ATG.Precision
