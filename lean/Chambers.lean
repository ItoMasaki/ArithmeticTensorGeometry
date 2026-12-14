import Lattice
import Mathlib.Data.Fintype.BigOperators

/-! The parity equations, tile equalities and physical boundary do not
depend on the choice of maximizing port. -/
noncomputable section
namespace ATG.Boundary.Lattice
open Finset
variable {Λ I A : Type} [AddCommGroup Λ] [DecidableEq Λ] [Fintype I] [DecidableEq I]
  (T : Finset Λ) (step : I → Λ) (k : I)

abbrev Edge := {p : Check T step × I // p.1.val - step p.2 ∉ T}
abbrev State (A : Type) := Check T step → I → A

def tile (o : ↥T) (j : I) : Check T step := ⟨_,reached T step _ o.property j⟩

def Copies (B : State T step A) :=
  ∀ (o : ↥T) (i j : I), B (tile T step o i) i = B (tile T step o j) j

def boundary (B : State T step A) (p : Edge T step) := B p.val.1 p.val.2

def embed (p : Input T step k) : Edge T step :=
  ⟨(p.val.1,p.val.2.val),p.property⟩

def inputs (B : State T step A) (p : Input T step k) := boundary T step B (embed T step k p)

def fill (x : Input T step k → A) (z : Check T step → A) : State T step A :=
  fun v i => if h : v.val - step i ∈ T then z (tile T step ⟨_,h⟩ k)
    else if he : i = k then z v else x ⟨(v,⟨i,he⟩),h⟩

variable (x : Input T step k → A) (z : Check T step → A)

theorem fill_top (v : Check T step) : fill T step k x z v k = z v := by
  unfold fill
  split
  · congr 1
    apply Subtype.ext
    simp [tile]
  · simp

theorem fill_other (v : Check T step) (j : Other k) :
    fill T step k x z v j.val = Sum.elim z x (source T step k v j) := by
  simp only [fill, source, dif_neg j.property]
  split <;> rfl

theorem fill_copies : Copies T step (fill T step k x z) := by
  intro o i j
  have h (a : I) : fill T step k x z (tile T step o a) a = z (tile T step o k) := by
    unfold fill
    rw [dif_pos (show (tile T step o a).val - step a ∈ T by simp [tile])]
    congr 2
    apply Subtype.ext
    simp [tile]
  exact (h i).trans (h j).symm

theorem inputs_fill : inputs T step k (fill T step k x z) = x := by
  funext p
  simp only [inputs, boundary, embed, fill, dif_neg p.property, dif_neg p.val.2.property]

theorem restore {B : State T step A} (h : Copies T step B) :
    fill T step k (inputs T step k B) (fun v => B v k) = B := by
  funext v i
  unfold fill
  split
  · next hv =>
      have ht := h ⟨v.val-step i,hv⟩ k i
      dsimp only
      rw [ht]
      congr 1
      apply Subtype.ext
      simp [tile]
  · split
    · next he => rw [he]
    · rfl

variable [AddCommGroup A] (P : Check T step → I → Equiv.Perm A)

def Code (B : State T step A) :=
  Copies T step B ∧ ∀ v, ∑ i, P v i (B v i) = 0

variable (g : Λ →+ ℝ) (top : ∀ i, i ≠ k → g (step i) < g (step k))

def orient := network T step k g top (fun v j => P v j.val) (fun v => P v k)

theorem code_iff :
    Code T step P (fill T step k x z) ↔ (orient T step k P g top).Valid x z := by
  rw [Code, and_iff_right (fill_copies T step k x z)]
  apply forall_congr'
  intro v
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => P v i (fill T step k x z v i)) k,
    fill_top]
  simp only [fill_other, Sweep.Valid, orient, network]

#print axioms code_iff

def complete : State T step A :=
  fill T step k x ((orient T step k P g top).solve x)

theorem code_complete : Code T step P (complete T step k x P g top) :=
  (code_iff T step k x _ P g top).mpr (Sweep.valid_solve _ _)

theorem complete_inputs {B : State T step A} (h : Code T step P B) :
    complete T step k (inputs T step k B) P g top = B := by
  let z := fun v => B v k
  have ht := restore T step k h.1
  have ok := (code_iff T step k (inputs T step k B) z P g top).mp (by
    change Code T step P (fill T step k _ (fun v => B v k))
    rw [ht]
    exact h)
  unfold complete
  rw [← Sweep.eq_solve _ ok]
  exact ht

/-- Projection of the same unoriented set of boundary words in every
strict chamber. No separate support is defined for different directions. -/
abbrev Words := {w : Edge T step → A // ∃ B, Code T step P B ∧ boundary T step B = w}

def readInputs (w : Words T step P) (p : Input T step k) : A := w.val (embed T step k p)

def chamber : Words T step P ≃ (Input T step k → A) where
  toFun := readInputs T step k P
  invFun x := ⟨_,_,code_complete T step k x P g top,rfl⟩
  left_inv w := by
    rcases w with ⟨w,B,h,rfl⟩
    apply Subtype.ext
    exact congrArg (boundary T step) (complete_inputs T step k P g top h)
  right_inv x := inputs_fill T step k x _

#print axioms chamber

open scoped Classical
variable [Fintype A] (σ : State T step A → Bool)

/-- Signed contraction indexed by the entire physical boundary, without a
chosen direction. Permutations on tile ends can be absorbed into P by
using the tile symbol as the coordinate of each internal port. -/
def coefficient (w : Edge T step → A) : ℤ :=
  ∑ B : State T step A, if Code T step P B ∧ boundary T step B = w
    then (if σ B then 1 else -1) else 0

include top in
theorem on_support {B : State T step A} (h : Code T step P B) :
    coefficient T step P σ (boundary T step B) = if σ B then 1 else -1 := by
  unfold coefficient
  rw [sum_eq_single B]
  · simp [h]
  · intro B' _ ne
    refine if_neg fun h' => ne ?_
    have hx : inputs T step k B' = inputs T step k B := by
      funext p
      exact congrFun h'.2 (embed T step k p)
    exact (complete_inputs T step k P g top h'.1).symm.trans
      ((congrArg (fun u => complete T step k u P g top) hx).trans
        (complete_inputs T step k P g top h))
  · simp

include top in
theorem nonzero (w : Edge T step → A) :
    coefficient T step P σ w ≠ 0 ↔ ∃ B, Code T step P B ∧ boundary T step B = w := by
  constructor
  · intro ne
    by_contra hn
    exact ne (sum_eq_zero fun B _ => if_neg fun h => hn ⟨B,h⟩)
  · rintro ⟨B,h,rfl⟩
    rw [on_support T step k P g top σ h]
    split <;> norm_num

include top in
/-- The incoming cardinality formula and parity equations give the exact
support size of the same signed contraction in every chamber. -/
theorem support_count :
    Fintype.card {w // coefficient T step P σ w ≠ 0} =
      Fintype.card A ^ (((checks T step).card - T.card) * (Fintype.card I - 1)) := by
  let e : {w // coefficient T step P σ w ≠ 0} ≃ Words T step P :=
    Equiv.subtypeEquivRight fun w => nonzero T step k P g top σ w
  rw [Fintype.card_congr (e.trans (chamber T step k P g top)), Fintype.card_fun, input_count]

#print axioms on_support
#print axioms support_count

section Joint
variable {L : Type} (I₀ A₀ : L → Type) [∀ i, Fintype (I₀ i)] [∀ i, DecidableEq (I₀ i)]
  [∀ i, AddCommGroup (A₀ i)] (steps : ∀ i, I₀ i → Λ) (peak : ∀ i, I₀ i)
  (perms : ∀ i, Check T (steps i) → I₀ i → Equiv.Perm (A₀ i))
  (strict : ∀ i j, j ≠ peak i → g (steps i j) < g (steps i (peak i)))

/-- Independent labels (including repeated copies) may use different
alphabets and maximizers in the same direction. -/
def jointChamber :
    (∀ i, Words T (steps i) (perms i)) ≃ (∀ i, Input T (steps i) (peak i) → A₀ i) :=
  Equiv.piCongrRight fun i => chamber T (steps i) (peak i) (perms i) g (strict i)

include strict in
theorem joint_count [Fintype L] [DecidableEq L] [∀ i, Fintype (A₀ i)] :
    Fintype.card (∀ i, Words T (steps i) (perms i)) =
      ∏ i, Fintype.card (A₀ i) ^
        (((checks T (steps i)).card - T.card) * (Fintype.card (I₀ i) - 1)) := by
  rw [Fintype.card_congr (jointChamber T g I₀ A₀ steps peak perms strict), Fintype.card_pi]
  exact prod_congr rfl fun i _ => by rw [Fintype.card_fun, input_count]

#print axioms joint_count
end Joint
end ATG.Boundary.Lattice
