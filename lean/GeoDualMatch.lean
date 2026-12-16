import GeoQuadBoundary

/-! At equality in the cycle perimeter bound the alternating cut has
zero mass. The other two balanced cuts separate both diagonals, and
their costs differ only on supports that are pairs of adjacent sites. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Ordinary Finset Filter Asymptotics
open scoped Classical

/-- A pair of adjacent sites in the cycle 0, 1, 2, 3. -/
def SidePair (s : Finset (Fin 4)) : Prop :=
  s.card = 2 ∧ s ≠ {0,2} ∧ s ≠ {1,3}

variable {A I : Type} [Fintype A]
    {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ}

namespace Cuts
variable (P : Cuts (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
include tight

/-- The two nonalternating directions exhaust the positive balanced cuts. -/
theorem cycle_balanced (M : Finset (Fin 4)) (pos : 0 < P.w M) (two : M.card = 2) :
    (M = {0,1} ∨ M = {0,3}) ∨ (Mᶜ = {0,1} ∨ Mᶜ = {0,3}) := by
  have zero : P.w {0,2} + P.w ({0,2} : Finset (Fin 4))ᶜ = 0 := by
    have h := cycle_perimeter P
    unfold quadMass at h
    linarith only [tight,h]
  have off : M ≠ {0,2} := by
    rintro rfl
    linarith only [pos,zero,P.nn ({0,2} : Finset (Fin 4))ᶜ]
  have off' : Mᶜ ≠ {0,2} := by
    intro eq
    rw [← eq,compl_compl] at zero
    linarith only [pos,zero,P.nn Mᶜ]
  clear pos
  revert M
  decide

/-- Active supply edges may form one matching if its cut minimizes
the number of missing demand bits. All other supports are unrestricted. -/
theorem choice_of_matching (L : Finset (Fin 4)) (side : L = {0,1} ∨ L = {0,3})
    (minimal : ∀ R : Finset (Fin 4), R = {0,1} ∨ R = {0,3} → missing L T t ≤ missing R T t)
    (edges : ∀ i, x i ≠ 0 → SidePair (S i) → S i = L ∨ (S i)ᶜ = L) :
    P.FourChoice T t S x := by
  have size : L.card = 2 ∧ 0 ∈ L := by rcases side with rfl|rfl <;> decide
  have across : ∀ s, (SidePair s → s = L ∨ sᶜ = L) → Cross L s →
      Cross {0,1} s ∧ Cross {0,3} s := by
    rcases side with rfl|rfl <;> unfold SidePair Cross <;> decide
  have cost (R : Finset (Fin 4)) (hr : R = {0,1} ∨ R = {0,3}) (i : I) :
      (if Cross L (S i) then x i else 0) ≤ if Cross R (S i) then x i else 0 := by
    by_cases z : x i = 0
    · simp [z]
    by_cases h : Cross L (S i)
    · obtain ⟨a,b⟩ := across (S i) (edges i z) h
      rcases hr with rfl|rfl <;> simp [a,b,h]
    simp [h]
  apply P.choice_of_balanced T t S x L size.1 size.2
  intro M pos two
  rcases P.cycle_balanced tight M pos two with h|h
  · exact ⟨minimal M h,cost M h⟩
  constructor
  · simpa only [missing,cross_compl] using minimal Mᶜ h
  simpa only [cross_compl] using cost Mᶜ h

/-- Choose the less expensive direction separately for each demand. -/
theorem choice_of_no_side (T : A → Finset (Fin 4)) (t : A → ℕ)
    (no : ∀ i, x i ≠ 0 → ¬ SidePair (S i)) : P.FourChoice T t S x := by
  rcases le_total (missing {0,1} T t) (missing {0,3} T t) with h|h
  · apply P.choice_of_matching tight _ (.inl rfl) _ (fun i z hs => (no i z hs).elim)
    rintro R (rfl|rfl) <;> first | exact h | exact le_rfl
  apply P.choice_of_matching tight _ (.inr rfl) _ (fun i z hs => (no i z hs).elim)
  rintro R (rfl|rfl) <;> first | exact h | exact le_rfl

end Cuts

variable [DecidableEq A] [Fintype I] [Nonempty I]

/-- The active supply sides lie in one matching, and the corresponding
cut misses no more demand bits than the other nonalternating cut. -/
theorem four_matching_quote (P : Cuts (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
    (L : Finset (Fin 4)) (side : L = {0,1} ∨ L = {0,3})
    (minimal : ∀ R : Finset (Fin 4), R = {0,1} ∨ R = {0,3} →
      Cuts.missing L T t ≤ Cuts.missing R T t)
    (edges : ∀ i, x i ≠ 0 → SidePair (S i) → S i = L ∨ (S i)ᶜ = L)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k :=
  four_choice_quote (P.choice_of_matching tight L side minimal edges) rel

/-- The active supply may use both diagonals and every triple.
The demand menu is independent and completely unrestricted. -/
theorem four_no_side_quote (P : Cuts (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
    (no : ∀ i, x i ≠ 0 → ¬ SidePair (S i)) (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k :=
  four_choice_quote (P.choice_of_no_side tight T t no) rel

theorem four_no_side_target [DecidableEq I] (P : Cuts (Fin 4)) (S : I → Finset (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
    (no : ∀ i, ¬ SidePair (S i)) : P.TargetTest S :=
  fun _ _ _ rel => four_no_side_quote P tight (fun i _ => no i) rel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 4 → E)
    (crossing : ∃ t u : ℝ, t ∈ Set.Icc 0 1 ∧ u ∈ Set.Icc 0 1 ∧
      (1-t) • p 0 + t • p 2 = (1-u) • p 1 + u • p 3)
include crossing

theorem four_hilbert_no_side_quote
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (no : ∀ i, x i ≠ 0 → ¬ SidePair (S i)) (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) p ≤
      sumPrice (fun i => hilbertWidth (S i) (hs i) p) x (hilbertWidth univ univ_nonempty p) +
        (k : ℝ) * hilbertWidth univ univ_nonempty p := by
  obtain ⟨P,w,tight⟩ := cycle_cuts p crossing
  simp only [← w]
  exact four_no_side_quote P tight no rel

variable [DecidableEq I]

theorem four_hilbert_no_side_target (S : I → Finset (Fin 4))
    (no : ∀ i, ¬ SidePair (S i)) :
    ∃ P : Cuts (Fin 4), (∀ s hs, width P.w s = hilbertWidth s hs p) ∧ P.TargetTest S := by
  obtain ⟨P,w,tight⟩ := cycle_cuts p crossing
  exact ⟨P,w,four_no_side_target P S tight no⟩

/-- High-precision spectral bound allowing both diagonals and all triples. -/
theorem four_hilbert_no_side_bound {K : Type} [RCLike K]
    {D : ℕ} {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis}
    (no : ∀ i, ¬ SidePair (S i))
    (active : Active K S) (hs : ∀ i, (S i).Nonempty)
    (hw : ∀ i, 0 < hilbertWidth (S i) (hs i) p) (hp : 0 < hilbertWidth univ univ_nonempty p)
    (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m)
    (bound : ∀ m, SpectralBound (spectrum K S active)
      (fun i => hilbertWidth (S i) (hs i) p) (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * hilbertWidth (S i) (hs i) p) -
      (c m + bits (2+h m) * hilbertWidth univ univ_nonempty p))) =o[atTop]
        (fun m => (n m : ℝ)) := by
  obtain ⟨P,w,test⟩ := four_hilbert_no_side_target p crossing S no
  simp only [← w] at hw hp bound ⊢
  exact Cuts.high_precision active test hw hp base even grow hd growth hc bound fast err

#print axioms Cuts.cycle_balanced
#print axioms Cuts.choice_of_matching
#print axioms Cuts.choice_of_no_side
#print axioms four_matching_quote
#print axioms four_no_side_quote
#print axioms four_no_side_target
#print axioms four_hilbert_no_side_quote
#print axioms four_hilbert_no_side_target
#print axioms four_hilbert_no_side_bound
end ATG.Geo
