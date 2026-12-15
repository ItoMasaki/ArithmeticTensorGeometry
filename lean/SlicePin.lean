import GeoCut

/-! Pin every private label to zero. Agreement on the remaining
coordinates is exactly the original test on the selected entries.
The resulting local dimensions count precisely the crossing letters. -/
noncomputable section
namespace ATG.Slices
open ATG.ModOrder ATG.Precision ATG.Geo Finset
open scoped Classical

variable {ι I : Type}

def core (S : I → Finset ι) (p : I) : Finset ι :=
  if 2 ≤ (S p).card then S p else ∅

theorem core_shared (S : I → Finset ι) :
    ∀ p i, i ∈ core S p → ∃ j ∈ core S p, j ≠ i := by
  intro p i hi
  by_cases h : 2 ≤ (S p).card
  · rw [core,if_pos h]
    exact exists_mem_ne h i
  · simp [core,h] at hi

theorem mem_core (S : I → Finset ι) (p : I) (i : ι) :
    i ∈ core S p ↔ Cross {i} (S p) := by
  simp only [Cross,mem_singleton,exists_eq_right]
  constructor
  · intro hi
    by_cases h : 2 ≤ (S p).card
    · exact ⟨by simpa [core,h] using hi,exists_mem_ne h i⟩
    · simp [core,h] at hi
  · rintro ⟨hi,j,hj,ne⟩
    have h : 2 ≤ (S p).card := one_lt_card.mpr ⟨j,hj,i,hi,ne⟩
    rwa [core,if_pos h]

variable [DecidableEq ι] [Fintype I] [DecidableEq I]

theorem pin_injective (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p) :
    ∃ e : (i : ι) → (labels (core S) d).axis i ↪ (labels S d).axis i,
      ∀ x, (labels S d).entries (fun i => e i (x i)) = (labels (core S) d).entries x := by
  let e (i : ι) (u : Readings (core S) d i) : Readings S d i :=
    fun p _ => if h : i ∈ core S p then u p h else ⟨0,hd p⟩
  have inj (i : ι) : Function.Injective (e i) := by
    intro u v h
    funext p hp
    have sub : core S p ⊆ S p := by unfold core; split <;> simp
    simpa only [e,dif_pos hp] using congrFun (congrFun h p) (sub hp)
  refine ⟨fun i => ⟨e i,inj i⟩,fun x => ?_⟩
  have iff : Agree S d (fun i => e i (x i)) ↔ Agree (core S) d x := by
    constructor
    · intro h p i j hi hj
      have sub : core S p ⊆ S p := by unfold core; split <;> simp
      simpa only [e,dif_pos hi,dif_pos hj] using h p i j (sub hi) (sub hj)
    · intro h p i j hi hj
      by_cases large : 2 ≤ (S p).card
      · have a : i ∈ core S p := by rwa [core,if_pos large]
        have b : j ∈ core S p := by rwa [core,if_pos large]
        simpa only [e,dif_pos a,dif_pos b] using h p i j a b
      · simp [e,core,large]
  change (if Agree S d (fun i => e i (x i)) then _ else _) =
    (if Agree (core S) d x then _ else _)
  simp only [iff]

theorem pin (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p) :
    ∃ e : (i : ι) → (labels (core S) d).axis i → (labels S d).axis i,
      ∀ x, (labels S d).entries (fun i => e i (x i)) = (labels (core S) d).entries x := by
  obtain ⟨e,he⟩ := pin_injective S d hd
  exact ⟨fun i => e i,he⟩

theorem core_card (S : I → Finset ι) (d : I → ℕ) (i : ι) :
    Fintype.card ((labels (core S) d).axis i) =
      ∏ p, (if Cross {i} (S p) then d p else 1) := by
  change Fintype.card (Readings (core S) d i) = _
  rw [Fintype.card_pi]
  refine prod_congr rfl fun p _ => ?_
  by_cases hit : Cross {i} (S p)
  · rw [if_pos hit]
    have h := (mem_core S p i).mpr hit
    let eq : (i ∈ core S p → Fin (d p)) ≃ Fin (d p) :=
      ⟨fun f => f h,fun a _ => a,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr eq).trans (Fintype.card_fin _)
  · rw [if_neg hit]
    have h := mt (mem_core S p i).mp hit
    exact Fintype.card_eq_one_iff.mpr
      ⟨fun u => False.elim (h u),fun f => funext fun u => False.elim (h u)⟩

#print axioms core_shared
#print axioms mem_core
#print axioms pin_injective
#print axioms pin
#print axioms core_card
end ATG.Slices
