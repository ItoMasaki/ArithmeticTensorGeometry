import PartitionTarget

/-! Four-site bounds with arbitrary finite label alphabets. Smaller
binary alphabets embed consistently at every reader of a label. On
a fixed cut a tuple of crossing letters indexes the decomposition. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Geo ATG.Precision Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]
    {S : I → Finset (Fin 4)} {d t : I → ℕ} {p : ℕ}

theorem binary_restriction (S : I → Finset (Fin 4)) (fit : ∀ j, 2 ^ t j ≤ d j) :
    ∃ e : ∀ i, (target S t).axis i → (labels S d).axis i,
      (fun x : Key (target S t).axis => (labels S d).entries (fun i => e i (x i))) =
        (target S t).entries := by
  let e : ∀ i, (target S t).axis i → (labels S d).axis i :=
    fun _ x j hj => Fin.castLE (fit j) (x j hj)
  have eq : (fun x : Key (target S t).axis => (labels S d).entries (fun i => e i (x i))) =
      (target S t).entries := by
    funext x
    have same : Agree S d (fun i => e i (x i)) ↔ Agree S (fun j => 2 ^ t j) x := by
      constructor
      · intro h j i k hi hk
        exact Fin.ext (congrArg (fun a : Fin (d j) => a.val) (h j i k hi hk))
      · intro h j i k hi hk
        exact congrArg (Fin.castLE (fit j)) (h j i k hi hk)
    simp only [labels,target,same]
  exact ⟨e,eq⟩

theorem labels_of_packing (fit : ∀ j, 2 ^ t j ≤ d j) (pack : Packing S t p) :
    2 ^ p ≤ rank (labels S d).entries := by
  obtain ⟨e,eq⟩ := binary_restriction S fit
  obtain ⟨J,inst,L,h,card⟩ := (rank_least (labels S d).entries).1
  have small := h.select e
  rw [eq] at small
  exact pack.lower.trans (rank_le ⟨J,inst,L,small,card⟩)

/-- Read a representative on the left for each crossing label.
An admissible row determines just one tuple of crossing letters. -/
theorem labels_upper {L : Finset (Fin 4)} (hc : Cross L univ)
    (S : I → Finset (Fin 4)) (d : I → ℕ) :
    rank (labels S d).entries ≤ ∏ j, if Cross L (S j) then d j else 1 := by
  let Tags := (j : {i // Cross L (S i)}) → Fin (d j.val)
  choose r hr left using fun j : {i // Cross L (S i)} => j.property.1
  let tag : Key (Readings S d) → Tags := fun x j => x (r j) j.val (hr j)
  let valid (P : Fin 4 → Prop) (x : Key (Readings S d)) :=
    ∀ j i k (hi : i ∈ S j) (hk : k ∈ S j), P i → P k → x i j hi = x k j hk
  let accept (u : Tags) (y : Key (Readings S d)) :=
    valid (· ∉ L) y ∧ ∀ j (c : Cross L (S j)) k (hk : k ∈ S j), k ∉ L → u ⟨j,c⟩ = y k j hk
  refine rank_le (fixed_subset L _ ⟨Tags,inferInstance,(fixed_iff hc).mpr ?_,?_⟩)
  · refine ⟨fun u x => if u = tag x then (if valid (· ∈ L) x then 1 else 0) else 0,
      fun u y => if accept u y then 1 else 0,fun x y => ?_⟩
    have iff : Agree S d (mix L x y) ↔ valid (· ∈ L) x ∧ accept (tag x) y := by
      constructor
      · intro h
        refine ⟨?_,?_,?_⟩
        · intro j i k hi hk il kl
          simpa [mix,il,kl] using h j i k hi hk
        · intro j i k hi hk ir kr
          simpa [mix,ir,kr] using h j i k hi hk
        · intro j c k hk kr
          simpa [mix,left,kr,tag] using h j (r ⟨j,c⟩) k (hr ⟨j,c⟩) hk
      · rintro ⟨hl,hright,matchTag⟩
        have across (j i k) (hi : i ∈ S j) (hk : k ∈ S j) (il : i ∈ L) (kr : k ∉ L) :
            x i j hi = y k j hk := by
          have c : Cross L (S j) := ⟨⟨i,hi,il⟩,⟨k,hk,kr⟩⟩
          exact (hl j i _ hi (hr ⟨j,c⟩) il (left _)).trans (matchTag j c k hk kr)
        intro j i k hi hk
        by_cases il : i ∈ L <;> by_cases kl : k ∈ L <;> simp only [mix,il,kl,if_pos,if_neg,not_false_eq_true]
        · exact hl j i k hi hk il kl
        · exact across j i k hi hk il kl
        · exact (across j k i hk hi kl il).symm
        · exact hright j i k hi hk il kl
    rw [sum_eq_single (tag x)]
    · by_cases h : valid (· ∈ L) x <;> simp [labels,iff,h]
    · intro u _ hu
      simp [hu]
    · simp
  · unfold Tags
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [← prod_filter,prod_subtype (univ.filter (fun j => Cross L (S j)))
      (p := fun j => Cross L (S j)) (by simp)]

#print axioms binary_restriction
#print axioms labels_of_packing
#print axioms labels_upper
end ATG.Partition
