import LiftCore
import ModProduct

/-! A common full-set selector can be enlarged by coordinate inclusion.
All labels in the original direct sum remain unchanged. -/
namespace ATG.Lift
open ATG.ModOrder ATG.Precision

variable {I ι : Type} [Fintype I] [DecidableEq ι]
  {S : I → Finset ι} {x : I → ℕ} {k l : ℕ}

def UniformWord (S : I → Finset ι) (x : I → ℕ) (k : ℕ)
    (u : Key (SupplyAxis S x k)) : Prop :=
  ∃ (j : Fin (2^k)) (p : I) (v : Fin (2^x p)), ∀ i, u i = (j, ⟨p, fun _ => v⟩)

open scoped Classical in
theorem supply_entry (S : I → Finset ι) (x : I → ℕ) (k : ℕ)
    (u : Key (SupplyAxis S x k)) :
    (supply S x k).entries u = if UniformWord S x k u then 1 else 0 := by
  simp only [supply]
  exact if_congr (Iff.refl _) rfl rfl

omit [Fintype I] [DecidableEq ι] in
theorem UniformWord.map {y : Key (SupplyAxis S x k)} (hy : UniformWord S x k y)
    (e : Fin (2^k) → Fin (2^l)) :
    UniformWord S x l (fun i => (e (y i).1, (y i).2)) := by
  obtain ⟨j,p,v,eq⟩ := hy
  exact ⟨e j,p,v,fun i => by simp only [eq]⟩

theorem supply_mono [Fintype ι] (S : I → Finset ι) (x : I → ℕ) {k l : ℕ} (h : k ≤ l) :
    supply S x k ≤ supply S x l := by
  classical
  let e : Fin (2^k) → Fin (2^l) := Fin.castLE (Nat.pow_le_pow_right (by decide) h)
  let d : Fin (2^l) → Fin (2^k) := Function.invFun e
  have left : Function.LeftInverse d e :=
    Function.leftInverse_invFun (by intro u v he; exact Fin.ext (congrArg (@Fin.val (2^l)) he))
  let changeSel (i : ι) (u : SupplyAxis S x k i) : SupplyAxis S x l i := (e u.1, u.2)
  apply Rel.reindex (supply S x l).dyadic changeSel
  intro y
  rw [supply_entry, supply_entry]
  apply if_congr _ rfl rfl
  constructor
  · exact fun hy => hy.map e
  · intro hy
    have back := hy.map d
    simp only [changeSel, left _, Prod.mk.eta] at back
    exact back

#print axioms supply_entry
#print axioms UniformWord.map
#print axioms supply_mono
end ATG.Lift
