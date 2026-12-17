import GeoRateReduceMenu
import GeoRateLimitDistinct

/-! For each finite nontrivial site set, a single menu of all supports
with at least two sites suffices. It is independent of the integer table.
The full set is a distinguished label with price equal to selector cost. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Finset

abbrev MenuLabel (ι : Type) := {s : Finset ι // 1 < s.card}

def fullMenu (ι : Type) (a : MenuLabel ι) : Finset ι := a.val

theorem fullMenu_nonempty (ι : Type) (a : MenuLabel ι) : (fullMenu ι a).Nonempty :=
  card_pos.mp (Nat.zero_lt_one.trans a.property)

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def menuWidth (p : ι → E) (a : MenuLabel ι) :=
  hilbertWidth (fullMenu ι a) (fullMenu_nonempty ι a) p

/-- There is no dependence on the number of input labels or their multiplicities. -/
theorem card_menuLabel (ι : Type) [Fintype ι] :
    Fintype.card (MenuLabel ι) = 2 ^ Fintype.card ι - (Fintype.card ι + 1) := by
  classical
  let singleton (i : ι) : Finset ι := {i}
  have complement : univ.filter (fun s : Finset ι => ¬ 1 < s.card) =
      insert ∅ (univ.image singleton) := by
    ext s
    simp only [mem_filter,mem_univ,true_and,not_lt,mem_insert,mem_image]
    constructor
    · intro h
      rcases h.eq_or_lt with one|zero
      · obtain ⟨i,rfl⟩ := card_eq_one.mp one
        exact Or.inr ⟨i,rfl⟩
      exact Or.inl (card_eq_zero.mp (by omega))
    · rintro (rfl|⟨i,rfl⟩) <;> simp [singleton]
  have h := Fintype.card_subtype_compl (fun s : Finset ι => 1 < s.card)
  rw [Fintype.card_subtype,complement,card_insert_of_not_mem (by simp [singleton]),
    card_image_of_injective _ (show Function.Injective singleton by
      intro i j h; simpa [singleton] using h),card_univ,Fintype.card_finset] at h
  unfold MenuLabel
  have le := Fintype.card_subtype_le (fun s : Finset ι => 1 < s.card)
  rw [Fintype.card_finset] at le
  omega

variable [Nontrivial ι]

def fullLabel (ι : Type) [Fintype ι] [Nontrivial ι] : MenuLabel ι :=
  ⟨univ,by rw [card_univ]; exact Fintype.one_lt_card⟩

instance menuLabel_nonempty (ι : Type) [Fintype ι] [Nontrivial ι] : Nonempty (MenuLabel ι) :=
  ⟨fullLabel ι⟩

theorem fullLabel_width (p : ι → E) :
    menuWidth p (fullLabel ι) = hilbertWidth univ univ_nonempty p := rfl

variable [DecidableEq ι]

omit [Nontrivial ι] in
theorem menuWidth_pos {p : ι → E} (inj : Function.Injective p) (a : MenuLabel ι) :
    0 < menuWidth p a := by
  obtain ⟨P,w,pair⟩ := hilbert_cuts p
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp a.property
  have sub : ({i,j} : Finset ι) ⊆ fullMenu ι a := insert_subset hi (singleton_subset_iff.mpr hj)
  rw [menuWidth,← w]
  exact (dist_pos.mpr (inj.ne ne)).trans_le
    ((pair i j).ge.trans (width_mono P.w P.nn sub))

omit [Nontrivial ι] in
theorem card_of_hilbertWidth_pos {s : Finset ι} {hs : s.Nonempty} {p : ι → E}
    (pos : 0 < hilbertWidth s hs p) : 1 < s.card := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  rw [← w] at pos
  by_contra! small
  obtain ⟨i,hi⟩ := hs
  have sub : s ⊆ {i} := fun j hj => mem_singleton.mpr (card_le_one.mp small j hj i hi)
  exact (not_le.mpr pos) ((width_mono P.w P.nn sub).trans_eq (width_singleton _ _))

/-- The universal comparison problem on this site set. The points need
not be distinct, provided each tested branch has positive width. -/
def HilbertMenuRate (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : ι → F),
    (∀ i, 0 < hilbertWidth (S i) (hs i) p) → 0 < hilbertWidth univ univ_nonempty p →
    PeakRateTest S (fun i => hilbertWidth (S i) (hs i) p) (hilbertWidth univ univ_nonempty p)

/-- Only integer placements in dimension at most the site count minus
one are needed. Every such table uses the very same family of supports. -/
def IntegerMenuFrontier (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] : Prop :=
  ∀ d ≤ Fintype.card ι - 1, ∀ z : ι → Fin d → ℤ,
    Function.Injective (integerPlacement z) →
    FrontierRateTest (fullMenu ι) (menuWidth (integerPlacement z))
      (hilbertWidth univ univ_nonempty (integerPlacement z))

theorem hilbertMenuRate_iff_integerMenuFrontier
    (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    HilbertMenuRate ι ↔ IntegerMenuFrontier ι := by
  constructor
  · intro test d _ z inj
    have hw := menuWidth_pos inj
    have hp : 0 < hilbertWidth univ univ_nonempty (integerPlacement z) := hw (fullLabel ι)
    exact (peakRateTest_iff_frontier hw hp).mp
      (test (MenuLabel ι) (fullMenu ι) (fullMenu_nonempty ι) _ (integerPlacement z) hw hp)
  intro test I _ _ _ S hs
  apply (hilbert_rate_iff_integer S hs).mpr
  apply (integer_rate_iff_distinct S hs).mpr
  intro d hd z inj pos hp
  let f (i : I) : MenuLabel ι := ⟨S i,card_of_hilbertWidth_pos (pos i)⟩
  have hw := menuWidth_pos inj
  have rate := (peakRateTest_iff_frontier hw hp).mpr (test d hd z inj)
  exact rate.pullback hw f

#print axioms hilbertMenuRate_iff_integerMenuFrontier
#print axioms fullMenu_nonempty
#print axioms card_menuLabel
#print axioms fullLabel_width
#print axioms menuWidth_pos
#print axioms card_of_hilbertWidth_pos
end ATG.Geo
