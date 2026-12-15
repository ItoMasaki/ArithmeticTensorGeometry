import SmallBound

/-! One ternary annihilator can retain nearly the whole diagonal.
On the unused coordinates a maximal support leaves no nonzero
ternary annihilator, so the small-span codimension controls their count. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Slices Finset
open scoped Classical

variable {D J : Type} [Fintype D]

private theorem maximal_support (f : J → D → ℚ) :
    ∃ (U : Finset D) (v : D → ℤ), Ternary v ∧ Annihilates f v ∧
      (∀ a ∈ U, v a ≠ 0) ∧ smallSpan (fun j (a : ↥(Uᶜ)) => f j a) = ⊥ := by
  let supp (v : D → ℤ) := univ.filter fun a => v a ≠ 0
  let choices := (univ : Finset (Finset D)).filter fun U =>
    ∃ v, Ternary v ∧ Annihilates f v ∧ supp v = U
  have mem {v : D → ℤ} (hv : Ternary v) (ha : Annihilates f v) : supp v ∈ choices :=
    mem_filter.mpr ⟨mem_univ _,v,hv,ha,rfl⟩
  have nonempty : choices.Nonempty :=
    ⟨_,mem (v := fun _ => 0) (by intro a; simp) (by intro j; simp)⟩
  obtain ⟨U,hU,best⟩ := choices.exists_max_image Finset.card nonempty
  obtain ⟨v,hv,ha,rfl⟩ := (mem_filter.mp hU).2
  let T := (supp v)ᶜ
  have van (a : D) (ht : a ∈ T) : v a = 0 := by
    simpa [T,supp] using ht
  refine ⟨supp v,v,hv,ha,fun _ h => (mem_filter.mp h).2,?_⟩
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,hann,rfl⟩
  let u (i : D) : ℤ := if hi : i ∈ T then w ⟨i,hi⟩ else 0
  have inside (a : T) : u a = w a := by simp [u]
  have outside (i : D) (hi : i ∉ T) : u i = 0 := dif_neg hi
  have ann : Annihilates f u := by
    intro j
    rw [← sum_subset (subset_univ T) (fun i _ hi => by simp [outside i hi]),
      sum_subtype T (p := fun i => i ∈ T) (fun _ => Iff.rfl)]
    simp only [inside]
    exact hann j
  have both : Annihilates f (v + u) := by
    intro j
    simp only [Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib,ha j,ann j,zero_add]
  have tern : Ternary (v + u) := by
    intro i
    by_cases h : i ∈ T
    · simpa only [Pi.add_apply,van i h,zero_add,u,dif_pos h] using hw ⟨i,h⟩
    · simpa only [Pi.add_apply,outside i h,add_zero] using hv i
  have sub : supp v ⊆ supp (v + u) := by
    intro i hi
    have ht : i ∉ T := fun h => mem_compl.mp h hi
    simpa only [supp,mem_filter,Pi.add_apply,outside i ht,add_zero] using hi
  have same := eq_of_subset_of_card_le sub (best _ (mem tern both))
  change (fun a : T => (w a : ℝ)) = 0
  funext a
  have hz : (v + u) a = 0 := by
    by_contra ne
    have hit : a.val ∈ supp (v + u) := mem_filter.mpr ⟨mem_univ _,ne⟩
    exact mem_compl.mp a.property (same.symm ▸ hit)
  rw [Pi.add_apply,van _ a.property,zero_add,inside] at hz
  simp [hz]

variable [Fintype J]

theorem ternary_support (f : J → D → ℚ) (h : ℕ) (hf : ∀ j a, Height h (f j a)) :
    ∃ (U : Finset D) (v : D → ℤ), Ternary v ∧ Annihilates f v ∧ (∀ a ∈ U, v a ≠ 0) ∧
      Fintype.card D ≤ U.card + Fintype.card J * (2*h + Nat.clog 2 (Fintype.card D) + 1) := by
  obtain ⟨U,v,hv,ann,nz,trivial⟩ := maximal_support f
  let g := fun j (a : ↥(Uᶜ)) => f j a
  have dim := smallCodim_add g
  rw [show smallSpan g = ⊥ from trivial,finrank_bot,add_zero] at dim
  have cost := smallCodim_le_bits g h (fun j a => hf j a)
  rw [dim,Fintype.card_coe] at cost
  refine ⟨U,v,hv,ann,nz,(card_add_card_compl U).symm.le.trans
    (Nat.add_le_add_left (cost.trans (Nat.mul_le_mul_left _ ?_)) _)⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.clog_mono_right 2 (card_le_univ _)) _) _

#print axioms ternary_support
end ATG.Partition
