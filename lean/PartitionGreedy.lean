import PartitionPacking

/-! A sufficient cut bound for packing words. A connected set of slots
can be thinned to at most three slots, one for each new site reached.
Removing those slots loses at most three bits on any cut. -/
namespace ATG.Partition
open ATG.Geo Finset
open scoped Classical

variable {E : Type} (T : E → Finset (Fin 4))

/-- Grow the reached set from a single site. A slot may meet more than
two sites, and may be selected more than once within this step. -/
private theorem thin (ok : E → Prop)
    (h : ∀ L, Cross L univ → ∃ e, ok e ∧ Cross L (T e)) :
    ∃ U : Finset E, U.card ≤ 3 ∧ (∀ e ∈ U, ok e) ∧
      ∀ L, Cross L univ → ∃ e ∈ U, Cross L (T e) := by
  have grow (n : ℕ) (hn : n ≤ 3) :
      ∃ V : Finset (Fin 4), V.card = n + 1 ∧
        ∃ U : Finset E, U.card ≤ n ∧ (∀ e ∈ U, ok e) ∧
          ∀ L, Cross L V → ∃ e ∈ U, Cross L (T e) := by
    induction n with
    | zero =>
      refine ⟨{0},by simp,∅,by simp,by simp,?_⟩
      simp [Cross]
    | succ n ih =>
      obtain ⟨V,hV,U,hU,good,connected⟩ := ih (by omega)
      have lt : V.card < (univ : Finset (Fin 4)).card := by
        rw [card_univ,Fintype.card_fin,hV]
        omega
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by omega)
      have cut : Cross V univ := ⟨⟨i,mem_univ _,hi⟩,
        not_subset.mp fun sub => not_le.mpr lt (card_le_card sub)⟩
      obtain ⟨e,he,⟨r,hr,rv⟩,s,hs,sv⟩ := h V cut
      refine ⟨insert s V,by rw [card_insert_of_not_mem sv,hV],insert e U,
        (card_insert_le _ _).trans (Nat.succ_le_succ hU),?_,?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact he
        · exact good a ha
      intro L hL
      by_cases old : Cross L V
      · obtain ⟨a,ha,hcross⟩ := connected L old
        exact ⟨a,mem_insert_of_mem ha,hcross⟩
      refine ⟨e,mem_insert_self _ _,?_⟩
      obtain ⟨⟨a,ha,al⟩,b,hb,bl⟩ := hL
      by_cases rl : r ∈ L
      · rcases mem_insert.mp hb with rfl | bv
        · exact ⟨⟨r,hr,rl⟩,⟨_,hs,bl⟩⟩
        · exact (old ⟨⟨r,rv,rl⟩,⟨b,bv,bl⟩⟩).elim
      · rcases mem_insert.mp ha with rfl | av
        · exact ⟨⟨_,hs,al⟩,⟨r,hr,rl⟩⟩
        · exact (old ⟨⟨a,av,al⟩,⟨r,rv,rl⟩⟩).elim
  obtain ⟨V,hV,sel⟩ := grow 3 le_rfl
  rwa [eq_univ_of_card V (by simpa using hV)] at sel

/-- At each step use only slots outside the union of earlier selections. -/
private theorem allocate {p : ℕ}
    (fresh : ∀ U : Finset E, U.card ≤ 3 * p → ∀ L, Cross L univ →
      ∃ e, e ∉ U ∧ Cross L (T e)) (n : ℕ) (hn : n ≤ p + 1) :
    ∃ U : Finset E, U.card ≤ 3 * n ∧ ∃ f : E → Option (Fin n),
      ∀ b : Fin n, ∀ L, Cross L univ → ∃ e ∈ U, Cross L (T e) ∧ f e = some b := by
  induction n with
  | zero => exact ⟨∅,by simp,fun _ => none,fun b => Fin.elim0 b⟩
  | succ n ih =>
    obtain ⟨U,hU,f,old⟩ := ih (by omega)
    obtain ⟨W,hW,new,cover⟩ := thin T (· ∉ U) (fresh U (by omega))
    refine ⟨U ∪ W,(card_union_le _ _).trans (by omega),
      fun e => if e ∈ U then (f e).map Fin.succ else some 0,?_⟩
    intro b L hL
    cases b using Fin.cases with
    | zero =>
      obtain ⟨e,he,cross⟩ := cover L hL
      exact ⟨e,mem_union_right _ he,cross,if_neg (new e he)⟩
    | succ b =>
      obtain ⟨e,he,cross,hf⟩ := old b L hL
      exact ⟨e,mem_union_left _ he,cross,by simp [he,hf]⟩

/-- More than `3 * p` bits crossing every proper cut suffice to route
`p + 1` bits. This is a sufficient condition, with no optimality claim. -/
theorem packing_of_min_cut {I : Type} [Fintype I]
    {S : I → Finset (Fin 4)} {t : I → ℕ} {p : ℕ}
    (h : ∀ L, Cross L univ → 3 * p < ∑ j, if Cross L (S j) then t j else 0) :
    Packing S t (p+1) := by
  let slots := Σ j, Fin (t j)
  let T : slots → Finset (Fin 4) := fun e => S e.1
  have fresh (U : Finset slots) (hU : U.card ≤ 3 * p) (L) (hL : Cross L univ) :
      ∃ e, e ∉ U ∧ Cross L (T e) := by
    let C := univ.filter fun e => Cross L (T e)
    have eq : C.card = ∑ j, if Cross L (S j) then t j else 0 := by
      unfold C
      rw [card_filter,Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : Cross L (S j) <;> simp [T,hj]
    have lt : U.card < C.card := hU.trans_lt ((h L hL).trans_eq eq.symm)
    obtain ⟨e,he,hu⟩ := not_subset.mp (show ¬ C ⊆ U from fun sub => not_le.mpr lt (card_le_card sub))
    exact ⟨e,hu,(mem_filter.mp he).2⟩
  obtain ⟨_,_,f,cover⟩ := allocate T fresh (p+1) le_rfl
  refine ⟨fun j a => f ⟨j,a⟩,?_⟩
  intro b L hL
  obtain ⟨⟨j,a⟩,_,hj,ha⟩ := cover b L hL
  exact ⟨j,hj,a,ha⟩

#print axioms packing_of_min_cut
end ATG.Partition
