import ModularMetric

/-! A finite subset of a spectral line has diagonal price equal to
its span. If each wire has an additive error, the upper estimate
needs one error term per edge of the chain in coordinate order. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : ModularPoint ι) {s : Finset ι}

omit [Fintype ι] in
/-- Peeling off the largest coordinate attaches just one new wire.
Repeated coordinates are allowed. -/
theorem range_bound (D : Finset ι → ℝ)
    (single : ∀ i, D {i} = 0)
    (attach_le : ∀ (t : Finset ι) (i : ι), i ∈ t → ∀ j, D (insert j t) ≤ D t + D {i,j})
    (hs : s.Nonempty) (x : ι → ℝ) {ε : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, D {i,j} ≤ |x i - x j| + ε) :
    D s ≤ s.sup' hs x - s.inf' hs x + (s.card - 1 : ℕ) * ε := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  obtain ⟨a,ha,top⟩ := exists_mem_eq_sup' hs x
  have sub := erase_subset a s
  rcases (s.erase a).eq_empty_or_nonempty with empty | more
  · have card := card_erase_add_one ha
    rw [empty,card_empty,zero_add] at card
    have zero : D s = 0 := by
      rw [← insert_erase ha,empty]
      exact single a
    rw [zero,← card,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,top]
    exact sub_nonneg.mpr (inf'_le x ha)
  obtain ⟨b,hb,best⟩ := exists_mem_eq_sup' more x
  have previous := ih _ (erase_ssubset ha) more
    (fun i hi j hj => h i (sub hi) j (sub hj))
  have attach := attach_le _ _ hb a
  rw [insert_erase ha] at attach
  have last := h b (sub hb) a ha
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ((le_sup' x (sub hb)).trans_eq top))] at last
  have low : s.inf' hs x ≤ (s.erase a).inf' more x :=
    le_inf' _ _ fun i hi => inf'_le x (sub hi)
  have card : s.card - 1 = ((s.erase a).card - 1) + 1 := by
    rw [← card_erase_of_mem ha,Nat.sub_add_cancel (card_pos.mpr more)]
  rw [top,card,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  rw [best] at previous
  linarith

theorem price_le_span_add (hs : s.Nonempty) (x : ι → ℝ) {ε : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, P.wire i j ≤ |x i - x j| + ε) :
    P.price s ≤ s.sup' hs x - s.inf' hs x + (s.card - 1 : ℕ) * ε :=
  range_bound P.price (fun _ => P.price_small (by simp)) (fun _ _ hi j => P.insert_le hi j)
    hs x h

theorem price_le_span (hs : s.Nonempty) (x : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, P.wire i j ≤ |x i - x j|) :
    P.price s ≤ s.sup' hs x - s.inf' hs x := by
  simpa using P.price_le_span_add hs x (ε := 0) (by simpa using h)

theorem price_eq_span (hs : s.Nonempty) (x : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, P.wire i j = |x i - x j|) :
    P.price s = s.sup' hs x - s.inf' hs x := by
  refine le_antisymm (P.price_le_span hs x (fun i hi j hj => (h i hi j hj).le)) ?_
  obtain ⟨a,ha,top⟩ := exists_mem_eq_sup' hs x
  obtain ⟨b,hb,bot⟩ := exists_mem_eq_inf' hs x
  rw [top,bot]
  exact (le_abs_self _).trans ((h a ha b hb).symm.trans_le (P.wire_le ha hb))

#print axioms price_le_span_add
#print axioms price_le_span
#print axioms price_eq_span
end ATG.Precision.ModularPoint
