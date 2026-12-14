import CompareLabel
import ComparePower

/-! Reading shared labels in the semiring of ordinary tensor classes.
A word encodes independent bits, a full diagonal is a family of copies
of the unit, and inactive labels have one possible value. -/
noncomputable section
namespace ATG.Ordinary
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem cls_of_equiv {K : Type} [Field K] {X Y : Raw ι K}
    (e : ∀ i, X.axis i ≃ Y.axis i)
    (h : ∀ x, X.entry x = Y.entry (fun i => e i (x i))) : cls X = cls Y := by
  refine cls_eq.mpr ⟨Raw.Res.of_equiv e h, Raw.Res.of_equiv (fun i => (e i).symm) ?_⟩
  intro y
  simpa only [Equiv.apply_symm_apply] using (h (fun i => (e i).symm (y i))).symm

private def packBits (n : ℕ) : (Fin n → Fin 2) ≃ Fin (2^n) :=
  Fintype.equivOfCardEq (by simp)

private def packLabel (S : Finset ι) (n : ℕ) (i : ι) :
    (Fin n → i ∈ S → Fin 2) ≃ (i ∈ S → Fin (2^n)) where
  toFun x hi := packBits n (fun j => x j hi)
  invFun y j hi := (packBits n).symm (y hi) j
  left_inv x := by funext j hi; simp
  right_inv y := by funext hi; simp

theorem cls_label_pow (K : Type) [RCLike K] (S : Finset ι) (n : ℕ) :
    cls (label K S (2^n)) = cls (label K S 2)^n := by
  rw [← cls_pow]
  symm
  apply cls_of_equiv (packLabel S n)
  intro x
  have eq : (∃ v : Fin (2^n), ∀ i hi, packLabel S n i (x i) hi = v) ↔
      ∀ j : Fin n, ∃ w : Fin 2, ∀ i hi, x i j hi = w := by
    constructor
    · rintro ⟨v, hv⟩ j
      refine ⟨(packBits n).symm v j, fun i hi => ?_⟩
      rw [← hv i hi]
      simp [packLabel]
    · intro h
      choose w hw using h
      exact ⟨packBits n w, fun i hi => congrArg (packBits n) (funext fun j => hw j i hi)⟩
  change (∏ j : Fin n, (label K S 2).entry (fun i => x i j)) = _
  simp only [label_entry]
  split
  · rename_i h
    exact prod_eq_one (fun j _ => if_pos (eq.mp h j))
  · rename_i h
    obtain ⟨j, hj⟩ := not_forall.mp (mt eq.mpr h)
    exact prod_eq_zero (mem_univ j) (if_neg hj)

private def fullEquiv (i : ι) : (i ∈ (univ : Finset ι) → Fin 2) ≃ Fin 2 × Unit where
  toFun y := (y (mem_univ _), ())
  invFun z _ := z.1
  left_inv _ := rfl
  right_inv _ := rfl

omit [Nonempty ι] in
private theorem test_one {K : Type} [Field K] (f : ∀ i, (1 : Raw ι K).axis i → K) :
    (1 : Raw ι K).test f = ∏ i, f i () := by
  change (∑ x : ι → Unit, (1 : K) * ∏ i, f i (x i)) = _
  simp

theorem cls_label_full (K : Type) [RCLike K] :
    cls (label K (univ : Finset ι) 2) = 2 := by
  trans cls ((1 : Raw ι K).copies (Fin 2))
  · apply cls_of_equiv fullEquiv
    intro x
    rw [label_entry, ← Raw.test_delta, Raw.test_copies]
    simp only [test_one]
    split
    · rename_i h
      obtain ⟨v,hv⟩ := h
      rw [sum_eq_single v]
      · symm
        apply prod_eq_one
        intro i _
        apply if_pos
        exact Prod.ext (hv i (mem_univ _)) rfl
      · intro j _ hj
        obtain ⟨i⟩ := (inferInstance : Nonempty ι)
        apply prod_eq_zero (mem_univ i)
        apply if_neg
        intro he
        exact hj ((congrArg Prod.fst he).symm.trans (hv i (mem_univ _)))
      · simp
    · rename_i h
      symm
      apply sum_eq_zero
      intro j _
      have ne : ¬ ∀ i, x i (mem_univ _) = j := fun e => h ⟨j,fun i _ => e i⟩
      obtain ⟨i,hi⟩ := not_forall.mp ne
      exact prod_eq_zero (mem_univ i) (if_neg (fun he => hi (congrArg Prod.fst he)))
  · rw [cls_copies, cls_one, mul_one, Fintype.card_fin, Nat.cast_ofNat]

variable [DecidableEq I]

private def bitSize (p q : I) : ℕ := 2 ^ (if q = p then 1 else 0 : ℕ)

private theorem inactive {p q : I} (h : q ≠ p) : Subsingleton (Fin (bitSize p q)) := by
  rw [show bitSize p q = 1 by simp [bitSize,h]]
  infer_instance

private def active (p : I) : Fin (bitSize p p) ≃ Fin 2 :=
  finCongr (by simp [bitSize])

private def bitEquiv (S : I → Finset ι) (p : I) (i : ι) :
    Readings S (bitSize p) i ≃ (i ∈ S p → Fin 2) where
  toFun y hi := active p (y p hi)
  invFun x q hq := if h : q = p then h.symm ▸ ((active p).symm (x (h ▸ hq)))
    else ⟨0,by unfold bitSize; positivity⟩
  left_inv y := by
    funext q hq
    by_cases h : q = p
    · subst q
      simp
    · exact (inactive h).elim _ _
  right_inv x := by funext hi; simp

variable [Fintype I]

theorem cls_label_bit (K : Type) [RCLike K] (S : I → Finset ι) (p : I) :
    cls (Raw.ofData (castData K (target S (fun q => if q = p then 1 else 0)))) =
      cls (label K (S p) 2) := by
  apply cls_of_equiv (bitEquiv S p)
  intro x
  have eq : Agree S (bitSize p) x ↔
      ∃ v : Fin 2, ∀ i hi, bitEquiv S p i (x i) hi = v := by
    constructor
    · intro h
      by_cases hs : (S p).Nonempty
      · obtain ⟨j,hj⟩ := hs
        exact ⟨active p (x j p hj), fun i hi => congrArg (active p) (h p i j hi hj)⟩
      · exact ⟨0,fun i hi => (hs ⟨i,hi⟩).elim⟩
    · rintro ⟨v,h⟩ q i j hi hj
      by_cases hp : q = p
      · subst q
        exact (active p).injective ((h i hi).trans (h j hj).symm)
      · exact (inactive hp).elim _ _
  rw [label_entry]
  change ((if Agree S (bitSize p) x then 1 else 0 : ℚ) : K) = _
  split
  · rename_i h
    rw [Rat.cast_one]
    exact (if_pos (eq.mp h)).symm
  · rename_i h
    rw [Rat.cast_zero]
    exact (if_neg (mt eq.mpr h)).symm

#print axioms cls_of_equiv
#print axioms cls_label_pow
#print axioms cls_label_full
#print axioms cls_label_bit
end ATG.Ordinary
