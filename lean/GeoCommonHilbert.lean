import GeoThreeFlat
import GeoMain

/-! A common evaluation determined by the distances of a placement.
Extend Hilbert width by zero on the empty set so that the price laws
also cover branches with no readers. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {ι E F : Type} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def placementWidth (p : ι → E) (s : Finset ι) : ℝ :=
  if hs : s.Nonempty then hilbertWidth s hs p else 0

theorem placementWidth_congr (p : ι → E) (q : ι → F)
    (same : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    placementWidth p = placementWidth q := by
  funext s
  by_cases hs : s.Nonempty
  · simpa only [placementWidth,dif_pos hs] using hilbert_congr s hs p q same
  · simp [placementWidth,hs]

variable [DecidableEq ι]

theorem placementWidth_cuts (p : ι → E) : ∃ P : Cuts ι, placementWidth p = width P.w := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  refine ⟨P,funext fun s => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [placementWidth]
  · rw [placementWidth,dif_pos hs,w s hs]

def hilbertFlatValue (p : ι → E) : Based ι → ℝ := commonLower (placementWidth p)

theorem hilbertFlatValue_congr (p : ι → E) (q : ι → F)
    (same : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    hilbertFlatValue p = hilbertFlatValue q :=
  congrArg commonLower (placementWidth_congr p q same)

variable [Nonempty ι]

theorem three_hilbert_common (small : Fintype.card ι ≤ 3) (p : ι → E) :
    CommonFlat (placementWidth p) (hilbertFlatValue p) := by
  obtain ⟨P,w⟩ := placementWidth_cuts p
  rw [hilbertFlatValue,w]
  exact three_common P small

/-- The same H realizes every finite family at the full Hilbert width. -/
theorem three_hilbert_simultaneous (small : Fintype.card ι ≤ 3) (p : ι → E) :
    ∃ H : Based ι → ℝ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty),
      ∃ M : Flat S (fun i => hilbertWidth (S i) (hs i) p) (hilbertWidth univ univ_nonempty p),
        M.H = H ∧ M.scale = hilbertWidth univ univ_nonempty p := by
  refine ⟨hilbertFlatValue p,?_⟩
  intro I _ _ _ S hs
  have ws : (fun i => hilbertWidth (S i) (hs i) p) = fun i => placementWidth p (S i) :=
    funext fun i => by rw [placementWidth,dif_pos (hs i)]
  have total : hilbertWidth univ univ_nonempty p = placementWidth p univ :=
    by rw [placementWidth,dif_pos univ_nonempty]
  rw [ws,total]
  exact (three_hilbert_common small p).simultaneous I S

theorem envelope_le_hilbertFlatValue (small : Fintype.card ι ≤ 3) (p : ι → E)
    (X : Based ι) : envelope X p ≤ hilbertFlatValue p X := by
  have common := three_hilbert_common small p
  refine envelope_le p _ common.mono common.nonneg ?_ X
  intro J _ _ S hs t
  simp only [common.on_target,placementWidth,dif_pos (hs _)]

#print axioms placementWidth_cuts
#print axioms hilbertFlatValue_congr
#print axioms three_hilbert_common
#print axioms three_hilbert_simultaneous
#print axioms envelope_le_hilbertFlatValue
end ATG.Geo
