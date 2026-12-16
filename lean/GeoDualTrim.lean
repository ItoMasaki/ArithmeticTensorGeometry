import GeoDualMatch

/-! Deleting the alternating partition gives a cut measure satisfying
the cycle perimeter identity. This changes no width for supports
contained in one diagonal, even when the placement is not cyclic. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

/-- Remove both orientations of the partition 02|13. -/
def trimAlternating (P : Cuts (Fin 4)) : Cuts (Fin 4) where
  w := fun M => if M = {0,2} ∨ M = ({0,2} : Finset (Fin 4))ᶜ then 0 else P.w M
  nn := fun M => by split <;> simp [P.nn]
  proper := fun M h => by simp [P.proper M h]

theorem trim_width (P : Cuts (Fin 4)) (s : Finset (Fin 4)) :
    width (trimAlternating P).w s = width P.w s -
      (if Cross {0,2} s then quadMass P {0,2} else 0) := by
  have split_mass (M : Finset (Fin 4)) :
      (trimAlternating P).w M = P.w M - ((if M = {0,2} then P.w M else 0) +
        (if M = ({0,2} : Finset (Fin 4))ᶜ then P.w M else 0)) := by
    by_cases h : M = {0,2}
    · simp +decide [h,trimAlternating]
    simp only [trimAlternating,h,false_or,if_false,zero_add]
    split <;> simp
  rw [width,width,← sum_filter,← sum_filter]
  simp only [split_mass,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_filter,
    mem_univ,true_and,cross_compl,quadMass]
  split <;> simp

theorem trim_tight (P : Cuts (Fin 4)) :
    2 * width (trimAlternating P).w univ =
      width (trimAlternating P).w {0,1} + width (trimAlternating P).w {1,2} +
      width (trimAlternating P).w {2,3} + width (trimAlternating P).w {3,0} := by
  rw [cycle_perimeter]
  simp [quadMass,trimAlternating]

theorem trim_le (P : Cuts (Fin 4)) (s : Finset (Fin 4)) :
    width (trimAlternating P).w s ≤ width P.w s := by
  rw [trim_width]
  apply sub_le_self
  split <;> simp [quadMass_nonneg]

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ}

/-- Keep the original supply price and evaluate the demand after deletion. -/
theorem four_trim_quote (P : Cuts (Fin 4))
    (no : ∀ i, x i ≠ 0 → ¬ SidePair (S i)) (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width (trimAlternating P).w (T a) ≤ P.quoteSupply S x k :=
  (four_no_side_quote _ (trim_tight P) no rel).trans
    (four_quote_dominates P _ (trim_le P) (width_nonneg _ (trimAlternating P).nn univ)
      (fun h => Cuts.width_of_zero_total (P := trimAlternating P) h))

/-- Active demand terms lie in one diagonal each. The supply may also
include triples and the full set. No perimeter assumption is needed. -/
theorem four_pairing_quote (P : Cuts (Fin 4))
    (no : ∀ i, x i ≠ 0 → ¬ SidePair (S i))
    (demand : ∀ a, t a ≠ 0 → ¬ Cross {0,2} (T a)) (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (four_trim_quote P no rel)
  intro a _
  by_cases h : t a = 0
  · simp [h]
  rw [trim_width,if_neg (demand a h),sub_zero]

/-- A menu on two disjoint pairs passes the target test for every
cut measure. Either pair may be used by any number of labels. -/
theorem four_pairing_target [DecidableEq I] (P : Cuts (Fin 4)) (S : I → Finset (Fin 4))
    (inside : ∀ i, S i ⊆ {0,2} ∨ S i ⊆ {1,3}) : P.TargetTest S := by
  have ok : ∀ s : Finset (Fin 4), s ⊆ {0,2} ∨ s ⊆ {1,3} → ¬ SidePair s ∧ ¬ Cross {0,2} s := by
    unfold SidePair Cross
    decide
  exact fun _ _ _ rel => four_pairing_quote P (fun i _ => (ok _ (inside i)).1)
    (fun i _ => (ok _ (inside i)).2) rel

#print axioms trim_width
#print axioms trim_tight
#print axioms trim_le
#print axioms four_trim_quote
#print axioms four_pairing_quote
#print axioms four_pairing_target
end ATG.Geo
