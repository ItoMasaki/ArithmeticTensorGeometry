import GeoCut

/-! One set of threshold cuts recovers every range of a real coordinate.
The nonzero weights are exactly the gaps between consecutive distinct
coordinate values. Ties need no ordering of the underlying sites. -/
noncomputable section
namespace ATG.Geo
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def gap (x : ι → ℝ) (L : Finset ι) : ℝ :=
  if h : L.Nonempty ∧ Lᶜ.Nonempty then
    max 0 (Lᶜ.inf' h.2 x - L.sup' h.1 x)
  else 0

theorem gap_nonneg (x : ι → ℝ) (L : Finset ι) : 0 ≤ gap x L := by
  unfold gap
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem gap_zero (x : ι → ℝ) (L : Finset ι) (h : ¬ Cross L univ) : gap x L = 0 := by
  apply dif_neg
  rintro ⟨⟨i,hi⟩,j,hj⟩
  exact h ⟨⟨i,mem_univ _,hi⟩,j,mem_univ _,mem_compl.mp hj⟩

theorem gap_lt {x : ι → ℝ} {L : Finset ι} (h : gap x L ≠ 0)
    {i j : ι} (hi : i ∈ L) (hj : j ∉ L) : x i < x j := by
  by_contra! le
  have hn : L.Nonempty ∧ Lᶜ.Nonempty := ⟨⟨i,hi⟩,j,mem_compl.mpr hj⟩
  exact h ((dif_pos hn).trans (max_eq_left (sub_nonpos.mpr
    ((inf'_le x (mem_compl.mpr hj)).trans (le.trans (le_sup' x hi))))))

private theorem next_gap (x : ι → ℝ) (i k : ι) (lt : x i < x k)
    (next : ∀ j, x i < x j → x k ≤ x j) :
    gap x (univ.filter fun j => x j ≤ x i) = x k - x i := by
  let L := univ.filter fun j => x j ≤ x i
  have hi : i ∈ L := by simp [L]
  have hk : k ∈ Lᶜ := by simp [L,lt]
  have hn : L.Nonempty ∧ Lᶜ.Nonempty := ⟨⟨i,hi⟩,k,hk⟩
  have top : L.sup' hn.1 x = x i :=
    le_antisymm (sup'_le _ _ fun j hj => (mem_filter.mp hj).2) (le_sup' x hi)
  have bot : Lᶜ.inf' hn.2 x = x k :=
    le_antisymm (inf'_le x hk) (le_inf' _ _ fun j hj => next j (by simpa [L] using hj))
  change gap x L = _
  rw [gap,dif_pos hn,top,bot,max_eq_right (sub_nonneg.mpr lt.le)]

private def jump (x : ι → ℝ) (i j : ι) (L : Finset ι) : ℝ :=
  if i ∈ L ∧ j ∉ L then gap x L else 0

private theorem step_jump (x : ι → ℝ) (i j k : ι) (lt : x i < x k) (le : x k ≤ x j)
    (next : ∀ m, x i < x m → x k ≤ x m) (L : Finset ι) :
    jump x i j L =
      (if L = univ.filter (fun m => x m ≤ x i) then gap x L else 0) + jump x k j L := by
  by_cases zero : gap x L = 0
  · simp [jump,zero]
  have init (a b : ι) (ab : x a ≤ x b) (hb : b ∈ L) : a ∈ L := by
    by_contra ha
    exact (not_lt_of_ge ab) (gap_lt zero hb ha)
  by_cases eq : L = univ.filter (fun m => x m ≤ x i)
  · rw [if_pos eq]
    have hi : i ∈ L := by simp [eq]
    have hj : j ∉ L := by simp [eq,lt.trans_le le]
    have hk : k ∉ L := by simp [eq,lt]
    simp [jump,hi,hj,hk]
  rw [if_neg eq,zero_add]
  have iff : i ∈ L ↔ k ∈ L := by
    refine ⟨fun hi => ?_, init i k lt.le⟩
    by_contra hk
    apply eq
    ext m
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hm => le_of_not_gt fun h => hk (init k m (next m h) hm),fun h => init m i h hi⟩
  simp only [jump,iff]

private theorem sum_jump (x : ι → ℝ) (i j : ι) (le : x i ≤ x j) :
    (∑ L, jump x i j L) = x j - x i := by
  generalize size : (univ.filter fun k => x i < x k).card = n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    rcases le.eq_or_lt with eq|lt
    · rw [eq,sub_self]
      apply sum_eq_zero
      intro L _
      unfold jump
      split
      · rename_i h
        exact by_contra fun nz => (ne_of_lt (gap_lt nz h.1 h.2)) eq
      · rfl
    let U := univ.filter fun m => x i < x m
    have hj : j ∈ U := by simp [U,lt]
    obtain ⟨k,hk,least⟩ := exists_min_image U x ⟨j,hj⟩
    have ik := (mem_filter.mp hk).2
    have kj := least j hj
    have next (m : ι) (h : x i < x m) : x k ≤ x m := least m (by simp [U,h])
    have dec : (univ.filter fun m => x k < x m).card < n := by
      rw [← size]
      apply card_lt_card
      refine ⟨fun m hm => mem_filter.mpr ⟨mem_univ _,ik.trans (mem_filter.mp hm).2⟩,?_⟩
      intro sub
      exact (lt_irrefl _) (mem_filter.mp (sub hk)).2
    simp_rw [step_jump x i j k ik kj next]
    rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),next_gap x i k ik next,ih _ dec k kj rfl]
    ring

open scoped Classical in
theorem sum_gap (x : ι → ℝ) (s : Finset ι) (hs : s.Nonempty) :
    (∑ L : Finset ι, if Cross L s then gap x L else 0) = s.sup' hs x - s.inf' hs x := by
  obtain ⟨i,hi,hlo⟩ := exists_mem_eq_inf' hs x
  obtain ⟨j,hj,hhi⟩ := exists_mem_eq_sup' hs x
  have lo (u : ι) (hu : u ∈ s) : x i ≤ x u := hlo ▸ inf'_le x hu
  have high (u : ι) (hu : u ∈ s) : x u ≤ x j := hhi ▸ le_sup' x hu
  rw [hlo,hhi,← sum_jump x i j (lo j hj)]
  refine sum_congr rfl fun L _ => ?_
  by_cases zero : gap x L = 0
  · simp [jump,zero]
  have cross : Cross L s ↔ i ∈ L ∧ j ∉ L := by
    refine ⟨?_,fun h => ⟨⟨i,hi,h.1⟩,j,hj,h.2⟩⟩
    rintro ⟨⟨a,ha,al⟩,b,hb,bl⟩
    refine ⟨?_,fun jl => (not_lt_of_ge (high b hb)) (gap_lt zero jl bl)⟩
    by_contra il
    exact (not_lt_of_ge (lo a ha)) (gap_lt zero al il)
  simp only [jump,cross]

open scoped Classical in
theorem line_weights (x : ι → ℝ) :
    ∃ w : Finset ι → ℝ, (∀ L, 0 ≤ w L) ∧ (∀ L, ¬ Cross L univ → w L = 0) ∧
      ∀ (s : Finset ι) (hs : s.Nonempty),
        (∑ L : Finset ι, if Cross L s then w L else 0) = s.sup' hs x - s.inf' hs x :=
  ⟨gap x,gap_nonneg x,gap_zero x,sum_gap x⟩

#print axioms line_weights
end ATG.Geo
