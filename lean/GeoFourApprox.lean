import GeoRanges
import GeoFourTarget

/-! Keep the most heavily weighted balanced partition and all singleton
partitions. Every pair is separated by balanced cuts of at least the
discarded mass. This bounds the remainder by a single cut price. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Real
open scoped Classical

variable {I A : Type} [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A]
    {S : I → Finset (Fin 4)} {T : A → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ}

theorem four_quote_dominates (P : Cuts (Fin 4)) (W : Finset (Fin 4) → ℝ)
    (le : ∀ s, W s ≤ width P.w s) (nn : 0 ≤ W univ)
    (zero : W univ = 0 → ∀ s, W s = 0) :
    sumPrice (fun i => W (S i)) x (W univ) + k * W univ ≤ P.quoteSupply S x k := by
  rcases nn.eq_or_lt with h|h
  · simp only [zero h.symm, sumPrice, if_true,mul_zero,add_zero]
    rcases (width_nonneg P.w P.nn univ).eq_or_lt with hp|hp
    · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total hp.symm]
    exact sup'_le _ _ fun _ _ => Cuts.quote_nonneg hp x k
  have scale := le univ
  refine add_le_add ((sumPrice_mono_scale _ _ h scale).trans ?_)
    (mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg k))
  have hp := h.trans_le scale
  rw [sumPrice,sumPrice,if_neg hp.ne',if_neg hp.ne']
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  apply log_le_log (sum_pos (fun _ _ => by positivity) univ_nonempty)
  exact sum_le_sum fun i _ => rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le _) (Nat.cast_nonneg _)) hp.le)

private def dropWeight (P : Cuts (Fin 4)) (L M : Finset (Fin 4)) : ℝ :=
  if M.card = 2 ∧ M ≠ L ∧ Mᶜ ≠ L then P.w M else 0

private theorem drop_bounds (P : Cuts (Fin 4)) (L M : Finset (Fin 4)) :
    0 ≤ dropWeight P L M ∧ dropWeight P L M ≤ P.w M := by
  unfold dropWeight
  split <;> simp [P.nn]

/-- A pair N can be missed by only the two orientations of its own partition. -/
private theorem lightest_drop (P : Cuts (Fin 4)) :
    ∃ L : Finset (Fin 4), L.card = 2 ∧ ∀ s : Finset (Fin 4), 2 ≤ s.card →
      (∑ M, dropWeight P L M) ≤ width P.w s := by
  let pairs := univ.filter fun L : Finset (Fin 4) => L.card = 2
  obtain ⟨L,hL,least⟩ := exists_min_image pairs (fun L => ∑ M, dropWeight P L M)
    ⟨{0,1},by decide⟩
  refine ⟨L,(mem_filter.mp hL).2,fun s hs => ?_⟩
  obtain ⟨N,sub,hn⟩ := exists_subset_card_eq hs
  refine (least N (mem_filter.mpr ⟨mem_univ _,hn⟩)).trans
    (le_trans ?_ (width_mono _ P.nn sub))
  refine sum_le_sum fun M _ => ?_
  by_cases yes : Cross M N
  · rw [if_pos yes]
    exact (drop_bounds P N M).2
  have no : ¬ (M.card = 2 ∧ M ≠ N ∧ Mᶜ ≠ N) := by
    rintro ⟨hm,ne,other⟩
    have split : N ⊆ M ∨ N ⊆ Mᶜ := by
      by_cases h : N ⊆ M
      · exact Or.inl h
      obtain ⟨j,hj,out⟩ := not_subset.mp h
      exact Or.inr fun i hi => mem_compl.mpr fun inside => yes ⟨⟨i,hi,inside⟩,j,hj,out⟩
    rcases split with h|h
    · exact ne (eq_of_subset_of_card_le h (by omega)).symm
    · exact other (eq_of_subset_of_card_le h (by simp [card_compl,hm,hn])).symm
  rw [if_neg yes,dropWeight,if_neg no]

/-- For any mixture, charge the retained and discarded cuts separately. -/
theorem four_quote_le_twice (P : Cuts (Fin 4)) (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ 2 * P.quoteSupply S x k := by
  obtain ⟨L,two,floor⟩ := lightest_drop P
  let d := ∑ M, dropWeight P L M
  have nn : 0 ≤ d := sum_nonneg fun M _ => (drop_bounds P L M).1
  let Q : Cuts (Fin 4) := ⟨fun M => P.w M - dropWeight P L M,
    fun M => sub_nonneg.mpr (drop_bounds P L M).2,
    fun M h => by simp [dropWeight,P.proper M h]⟩
  have keep (M : Finset (Fin 4)) (pos : 0 < Q.w M) (hm : M.card = 2) :
      M = L ∨ Mᶜ = L := by
    by_contra! no
    simp [Q,dropWeight,hm,no.1,no.2] at pos
  have one : ∑ a, (t a : ℝ) * width Q.w (T a) ≤ Q.quoteSupply S x k := by
    refine four_quote Q ?_ rel
    by_cases h : 0 ∈ L
    · exact ⟨L,two,h,keep⟩
    refine ⟨Lᶜ,by simp [card_compl,two],mem_compl.mpr h,fun M hp hm => ?_⟩
    rcases keep M hp hm with e|e
    · exact Or.inr (congrArg HasCompl.compl e)
    · exact Or.inl (by rw [← e,compl_compl])
  have le (s) : width Q.w s ≤ width P.w s := by
    refine sum_le_sum fun M _ => ?_
    split
    · exact sub_le_self _ (drop_bounds P L M).1
    · exact le_rfl
  have main := one.trans (four_quote_dominates P _ le (width_nonneg Q.w Q.nn univ)
    (fun h => Cuts.width_of_zero_total (P := Q) h))
  -- A single cut attaining the largest demand bounds the discarded average.
  obtain ⟨M,_,maximal⟩ := exists_max_image univ (fun M => price M (target T t))
    ⟨{0},mem_univ _⟩
  have rest : d * price M (target T t) ≤ P.quoteSupply S x k := by
    by_cases pos : 0 < d ∧ Cross M univ
    · have le' (s) : spanPrice M d s ≤ width P.w s := by
        unfold spanPrice
        split
        · rename_i cross
          obtain ⟨⟨i,hi,inM⟩,j,hj,out⟩ := cross
          have ne : i ≠ j := fun eq => out (eq ▸ inM)
          exact floor s (by simpa [ne] using card_le_card (insert_subset hi (singleton_subset_iff.mpr hj)))
        · exact width_nonneg _ P.nn _
      refine (mul_le_mul_of_nonneg_left (price_mono M rel) nn).trans ?_
      rw [price_supply M S pos.2,mul_add,mul_comm d (k:ℝ),← sum_formula M S x pos.1]
      simpa only [spanPrice,if_pos pos.2] using
        (four_quote_dominates (S := S) (x := x) (k := k) P (spanPrice M d) le'
          (by simpa [spanPrice,pos.2] using nn)
          (by simp [spanPrice,pos.2,pos.1.ne']))
    have z : d * price M (target T t) = 0 := by
      rcases nn.eq_or_lt with h|h
      · rw [← h,zero_mul]
      have off (s) : ¬ Cross M s := by
        rintro ⟨⟨i,_,a⟩,j,_,b⟩
        exact pos ⟨h,⟨i,mem_univ _,a⟩,j,mem_univ _,b⟩
      simp [price_target,off]
    rw [z]
    rcases (width_nonneg P.w P.nn univ).eq_or_lt with h|h
    · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total h.symm]
    exact Cuts.quote_nonneg h x k
  rw [two_mul]
  refine le_trans ?_ (add_le_add main rest)
  unfold d
  rw [← P.labels_value,← Q.labels_value,Cuts.value,Cuts.value,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun N hN => ?_
  have h := mul_le_mul_of_nonneg_left (maximal N hN) (drop_bounds P L N).1
  simp only [Q,sub_mul]
  linarith only [h]

#print axioms four_quote_dominates
#print axioms four_quote_le_twice
end ATG.Geo
