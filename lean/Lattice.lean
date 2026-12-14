import BoundarySweep
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Linarith

/-! One shared label on a finite region in an additive lattice.
Only the direction of the maximizing port is needed, not a total ordering
of the centers or integrality of the physical coordinates. -/
noncomputable section
namespace ATG.Boundary.Lattice
open Finset

variable {Λ I : Type} [AddCommGroup Λ] [DecidableEq Λ] [Fintype I] [DecidableEq I]
  (T : Finset Λ) (step : I → Λ) (k : I)

def checks := univ.biUnion fun i : I => T.image (· + step i)
abbrev Check := ↥(checks T step)
abbrev Other := {j : I // j ≠ k}

abbrev Input := {p : Check T step × Other k // p.1.val - step p.2.val ∉ T}
abbrev Output := {v : Check T step // v.val - step k ∉ T}

omit [DecidableEq I] in
theorem reached (o : Λ) (h : o ∈ T) (i : I) : o + step i ∈ checks T step :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨o,h,rfl⟩⟩

def source (v : Check T step) (j : Other k) : Check T step ⊕ Input T step k :=
  if h : v.val - step j.val ∈ T then
    Sum.inl ⟨_, reached T step _ h k⟩
  else Sum.inr ⟨(v,j),h⟩

variable (g : Λ →+ ℝ)

def level (v : Check T step) := ((checks T step).filter fun w => g v.val < g w).card

omit [DecidableEq I] in
theorem earlier (top : ∀ j, j ≠ k → g (step j) < g (step k))
    (v : Check T step) (j : Other k) (u : Check T step)
    (h : source T step k v j = Sum.inl u) : level T step g u < level T step g v := by
  have hu : g v.val < g u.val := by
    unfold source at h
    split at h
    · cases h
      simp only [map_add, map_sub]
      linarith [top j.val j.property]
    · contradiction
  apply card_lt_card
  refine ⟨fun w hw => ?_, ?_⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hw).1, hu.trans (mem_filter.mp hw).2⟩
  · intro sub
    exact (lt_irrefl _) (mem_filter.mp (sub (mem_filter.mpr ⟨u.property,hu⟩))).2

variable {A : Type}

def network (top : ∀ j, j ≠ k → g (step j) < g (step k))
    (pin : Check T step → Other k → Equiv.Perm A) (pout : Check T step → Equiv.Perm A) :
    Sweep (Check T step) (Other k) (Input T step k) A where
  source := source T step k
  level := level T step g
  earlier := earlier T step k g top
  incoming := pin
  outgoing := pout

def internal :
    {p : Check T step × Other k // p.1.val - step p.2.val ∈ T} ≃ ↥T × Other k where
  toFun p := (⟨_,p.property⟩, p.val.2)
  invFun p := ⟨(⟨_,reached T step p.1.val p.1.property p.2.val⟩, p.2), by
    simp⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem input_count : Fintype.card (Input T step k) =
    ((checks T step).card - T.card) * (Fintype.card I - 1) := by
  rw [Fintype.card_subtype_compl, Fintype.card_congr (internal T step k),
    Fintype.card_prod, Fintype.card_prod, ← Nat.sub_mul]
  simp [Other, Check, Fintype.card_subtype_compl]

#print axioms input_count
#print axioms earlier
end ATG.Boundary.Lattice
