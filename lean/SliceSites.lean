import SlicePin
import GeoCapacity

/-! The local dimension after pinning counts labels crossing a singleton
cut. For dyadic targets it agrees with the capacity of that cut. -/
noncomputable section
namespace ATG.Slices
open ATG.ModOrder ATG.Precision ATG.Geo Finset
open scoped Classical

variable {ι I : Type} [Fintype I]

def siteDim (S : I → Finset ι) (d : I → ℕ) (i : ι) : ℕ :=
  ∏ p, (if Cross {i} (S p) then d p else 1)

theorem siteDim_pos (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p) (i : ι) :
    0 < siteDim S d i :=
  prod_pos fun p _ => iteInduction (fun _ => hd p) (fun _ => Nat.zero_lt_one)

variable [DecidableEq ι] [DecidableEq I]

theorem siteDim_power (S : I → Finset ι) (d : I → ℕ) (n : ℕ) (i : ι) :
    Fintype.card (Axis (labels (core S) d).axis n i) = siteDim S d i ^ n := by
  simp only [Axis,Fintype.card_fun,Fintype.card_fin,core_card,siteDim]

theorem siteDim_target [Fintype ι] (S : I → Finset ι) (t : I → ℕ) (i : ι) :
    siteDim S (fun p => 2 ^ t p) i = capacity {i} (target S t) := by
  haveI : Nonempty ι := ⟨i⟩
  rw [siteDim,target_capacity,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun p _ => ?_
  by_cases h : Cross {i} (S p) <;> simp [h]

#print axioms siteDim_pos
#print axioms siteDim_power
#print axioms siteDim_target
end ATG.Slices
