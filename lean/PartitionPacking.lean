import GeoCut

/-! Each bit of the diagonal word can travel along its own connected
family of labels. Different bits use disjoint slots of a label. -/
noncomputable section
namespace ATG.Partition
open ATG.Precision ATG.Geo Finset
open scoped Classical

/-- An unused label bit is marked `none`. The labels carrying each given
bit must cross every proper cut. -/
def Packing {I : Type} (S : I → Finset (Fin 4)) (t : I → ℕ) (p : ℕ) : Prop :=
  ∃ alloc : ∀ j, Fin (t j) → Option (Fin p),
    ∀ b : Fin p, ∀ L, Cross L univ → ∃ j, Cross L (S j) ∧ ∃ a, alloc j a = some b

variable {I : Type} {S : I → Finset (Fin 4)} {t : I → ℕ} {p : ℕ}

/-- It suffices for the labels with at least `p` bits to be connected. -/
theorem packing_of_connected (h : ∀ L, Cross L univ → ∃ j, Cross L (S j) ∧ p ≤ t j) :
    Packing S t p := by
  refine ⟨fun _ a => if h : a.val < p then some ⟨a.val,h⟩ else none, ?_⟩
  intro b L hL
  obtain ⟨j,hj,ht⟩ := h L hL
  refine ⟨j,hj,⟨b.val,b.isLt.trans_le ht⟩,?_⟩
  simp [b.isLt]

variable [Fintype I] [DecidableEq I]

/-- Copy the indicated bits into each local reading. If a bit differs
from its value at site 3, the cut of readers having that value exposes
a disagreement on a label carrying the bit. -/
theorem Packing.diagonal (h : Packing S t p) :
    ∃ e : ∀ i, (Fin p → Fin 2) → (target S t).axis i,
      ∀ x : Fin 4 → (Fin p → Fin 2),
        (target S t).entries (fun i => e i (x i)) = if (∀ i, x i = x 3) then 1 else 0 := by
  obtain ⟨alloc,cover⟩ := h
  let encode : ∀ j, (Fin (t j) → Fin 2) ≃ Fin (2 ^ t j) :=
    fun _ => Fintype.equivOfCardEq (by simp [Fintype.card_fun])
  let e : ∀ i, (Fin p → Fin 2) → Readings S (fun j => 2 ^ t j) i :=
    fun _ word j _ => encode j fun a => (alloc j a).elim 0 word
  refine ⟨e,fun x => ?_⟩
  have agree : Agree S (fun j => 2 ^ t j) (fun i => e i (x i)) ↔ ∀ i, x i = x 3 := by
    constructor
    · intro hx i
      funext b
      by_contra hi
      let L := univ.filter fun k => x k b = x 3 b
      have mem (k) : k ∈ L ↔ x k b = x 3 b := by simp [L]
      have cut : Cross L univ :=
        ⟨⟨3,mem_univ _,(mem 3).mpr rfl⟩,⟨i,mem_univ _,mt (mem i).mp hi⟩⟩
      obtain ⟨j,⟨⟨r,hr,rl⟩,⟨s,hs,sl⟩⟩,a,ha⟩ := cover b L cut
      have eq : x r b = x s b := by
        simpa [ha] using congrFun ((encode j).injective (hx j r s hr hs)) a
      exact sl ((mem s).mpr (eq.symm.trans ((mem r).mp rl)))
    · intro hx j r s hr hs
      simp only [e,hx r,hx s]
  simp only [target,labels,agree]

#print axioms packing_of_connected
#print axioms Packing.diagonal
end ATG.Partition
