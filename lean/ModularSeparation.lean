import ModularCompact
import ModularAmplify

/-! A family of prescribed positive values can fail to extend only
if a single finite product versus sum-of-products test separates it
from the entire modular spectrum. The pointwise strict inequality is
not identified here with the modular order. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset

/-- One choice of multiplicities for a fixed list of tests. -/
structure Comparison (n : ℕ) where
  e : ℕ
  copies : ℕ
  positive : 0 < copies
  counts : Fin n × Bool → ℕ

namespace Comparison
variable {n : ℕ} (C : Comparison n) {ι : Type} (X : Fin n → Based ι)

def lhs (g : Fin n → ℝ) := (C.copies : ℝ) * amplifyBase g C.e
def rhs (g : Fin n → ℝ) := ∑ j, (C.counts j : ℝ) * amplifyVariant g C.e j

def bundle (d : Fin n → ℕ) :=
  pointProd fun i => pointProd fun _ : Fin (d i) => X i

def altered (j : Fin n × Bool) (i : Fin n) : ℕ :=
  if i = j.1 then (if j.2 then 2*C.e else 0) else C.e

variable [Nonempty ι]

def left := pointSum fun _ : Fin C.copies => bundle X (fun _ => C.e)

def right := pointSum fun j => pointSum fun _ : Fin (C.counts j) => bundle X (C.altered j)

variable [Fintype ι] [DecidableEq ι] (P : ModularPoint ι)

omit [Nonempty ι] in
theorem eval_bundle (d : Fin n → ℕ) :
    P.Φ (bundle X d) = ∏ i, (P.Φ (X i)) ^ d i := by
  simp [bundle,P.product]

theorem eval_left : P.Φ (C.left X) = C.lhs (P.Φ ∘ X) := by
  simp [left,lhs,P.sum,eval_bundle,amplifyBase]

theorem eval_right : P.Φ (C.right X) = C.rhs (P.Φ ∘ X) := by
  simp [right,rhs,P.sum,eval_bundle,amplifyVariant,altered]

#print axioms eval_left
#print axioms eval_right
end Comparison

namespace ModularPoint
universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {T : Type u}

/-- The list is injective and includes all marked tests. In particular,
each of the two new wires in an insertion problem occurs exactly once. -/
def Separated (X : T → Based ι) (f : T → ℝ) (seed : Finset T) : Prop :=
  ∃ (n : ℕ) (v : Fin n ↪ T) (C : Comparison n), (↑seed : Set T) ⊆ Set.range v ∧
    2 * C.rhs (f ∘ v) < C.lhs (f ∘ v) ∧
    ∀ P : ModularPoint ι, P.Φ (C.left (X ∘ v)) < P.Φ (C.right (X ∘ v))

theorem separation_iff (X : T → Based ι) (hx : ∀ i, (X i).entries ≠ 0)
    (f : T → ℝ) (hf : ∀ i, 0 < f i) (seed : Finset T) (hne : seed.Nonempty) :
    Separated X f seed ↔ ¬ ∃ P : ModularPoint ι, ∀ i, P.Φ (X i) = f i := by
  classical
  constructor
  · rintro ⟨n,v,C,_,gap,strict⟩ ⟨P,h⟩
    have bad := strict P
    have eq : P.Φ ∘ (X ∘ v) = f ∘ v := funext fun i => h (v i)
    rw [C.eval_left,C.eval_right,eq] at bad
    have nn := P.nonneg (C.right (X ∘ v))
    rw [C.eval_right,eq] at nn
    linarith
  intro fail
  obtain ⟨s,σ,pos,hit⟩ := finite_gap X f fail
  let u := seed ∪ s
  let E := (Fintype.equivFin (↥u)).symm
  let v : Fin (Fintype.card (↥u)) ↪ T := ⟨fun i => (E i).val,Subtype.val_injective.comp E.injective⟩
  have covers (i : T) (hi : i ∈ u) : i ∈ Set.range v := by
    exact ⟨E.symm ⟨i,hi⟩,congrArg Subtype.val (E.apply_symm_apply ⟨i,hi⟩)⟩
  have sub : (↑seed : Set T) ⊆ Set.range v := fun i hi => covers i (mem_union_left s hi)
  obtain ⟨x,hx'⟩ := hne
  obtain ⟨a,_⟩ := sub hx'
  letI : Nonempty (Fin (Fintype.card (↥u))) := ⟨a⟩
  obtain ⟨e,L,M,hl,gap,all⟩ := amplify_separation (f ∘ v) (fun i => hf _) pos
  let C : Comparison (Fintype.card (↥u)) := ⟨e,L,hl,M⟩
  refine ⟨_,v,C,sub,gap,fun P => ?_⟩
  rw [C.eval_left,C.eval_right]
  apply all (P.Φ ∘ (X ∘ v)) (fun i => (P.pos_iff _).mpr (hx _))
  obtain ⟨i,hi,bad⟩ := hit P
  obtain ⟨j,rfl⟩ := covers i (mem_union_right seed hi)
  exact ⟨j,bad⟩

/-- This is the reverse implication of the spectral comparison theorem.
It is a separate hypothesis only when turning a separator into a modular
comparison of tensors. -/
def ReflectsStrict (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ X Y : Based ι, (∀ P : ModularPoint ι, P.Φ X < P.Φ Y) → X ≤ Y

/-- One bit of rounding loss on the sum side is harmless. -/
theorem realization_of_factor_two (reflects : ReflectsStrict ι)
    (X : T → Based ι) (hx : ∀ i, (X i).entries ≠ 0)
    (f : T → ℝ) (hf : ∀ i, 0 < f i) (seed : Finset T) (hne : seed.Nonempty)
    (test : ∀ (n : ℕ) (v : Fin n ↪ T) (C : Comparison n), (↑seed : Set T) ⊆ Set.range v →
      C.left (X ∘ v) ≤ C.right (X ∘ v) → C.lhs (f ∘ v) ≤ 2 * C.rhs (f ∘ v)) :
    ∃ P : ModularPoint ι, ∀ i, P.Φ (X i) = f i := by
  by_contra fail
  obtain ⟨n,v,C,sub,lt,strict⟩ := (separation_iff X hx f hf seed hne).mpr fail
  exact not_le_of_gt lt (test n v C sub (reflects _ _ strict))

theorem realization_iff (reflects : ReflectsStrict ι)
    (X : T → Based ι) (hx : ∀ i, (X i).entries ≠ 0)
    (f : T → ℝ) (hf : ∀ i, 0 < f i) (seed : Finset T) (hne : seed.Nonempty) :
    (∃ P : ModularPoint ι, ∀ i, P.Φ (X i) = f i) ↔
    ∀ (n : ℕ) (v : Fin n ↪ T) (C : Comparison n), (↑seed : Set T) ⊆ Set.range v →
      C.left (X ∘ v) ≤ C.right (X ∘ v) → C.lhs (f ∘ v) ≤ C.rhs (f ∘ v) := by
  constructor
  · rintro ⟨P,h⟩ n v C _ rel
    have le := P.mono rel
    have eq : P.Φ ∘ (X ∘ v) = f ∘ v := funext fun i => h (v i)
    rwa [C.eval_left,C.eval_right,eq] at le
  intro test
  apply realization_of_factor_two reflects X hx f hf seed hne
  intro n v C sub rel
  have h := test n v C sub rel
  have nn : 0 ≤ C.lhs (f ∘ v) := mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg fun i _ => pow_nonneg (hf _).le _)
  linarith

#print axioms separation_iff
#print axioms realization_of_factor_two
#print axioms realization_iff
end ModularPoint
end ATG.Precision
