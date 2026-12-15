import GeoHilbert

/-! A placement-dependent monotone on all based dyadic tensors.
Take the supremum of the geometric values of all obtainable products
of shared bits. Cut values bound this supremum simultaneously, and
certify equality on every such product. No spectral laws are assumed. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
variable {ι I E : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def claims (X : Based ι) (p : ι → E) : Set ℝ :=
  {r | r = 0 ∨ ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (S : J → Finset ι) (hs : ∀ i, (S i).Nonempty) (t : J → ℕ),
    target S t ≤ X ∧ r = ∑ i, (t i : ℝ) * hilbertWidth (S i) (hs i) p}

def envelope (X : Based ι) (p : ι → E) : ℝ := sSup (claims X p)

omit [Nonempty ι] in
theorem claims_nonempty (X : Based ι) (p : ι → E) : (claims X p).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem claims_le (X : Based ι) (p : ι → E) (P : Cuts ι)
    (hw : ∀ (s : Finset ι) (hs : s.Nonempty), width P.w s = hilbertWidth s hs p) :
    P.value X ∈ upperBounds (claims X p) := by
  rintro r (rfl | ⟨J,fin,dec,S,hs,t,h,rfl⟩)
  · exact P.nonnegative X
  · have e := P.mono h
    rw [P.labels_value] at e
    simpa only [← hw] using e

theorem claims_bdd (X : Based ι) (p : ι → E) : BddAbove (claims X p) := by
  obtain ⟨P,hw,_⟩ := hilbert_cuts p
  exact ⟨_,claims_le X p P hw⟩

theorem envelope_nonneg (X : Based ι) (p : ι → E) : 0 ≤ envelope X p :=
  le_csSup (claims_bdd X p) (show 0 ∈ claims X p from Or.inl rfl)

theorem envelope_mono (p : ι → E) : Monotone (fun X : Based ι => envelope X p) := by
  intro X Y h
  refine csSup_le (claims_nonempty X p) fun r hr => le_csSup (claims_bdd Y p) ?_
  rcases hr with hz | ⟨J,fin,dec,S,hs,t,hx,e⟩
  · exact Or.inl hz
  · exact Or.inr ⟨J,fin,dec,S,hs,t,hx.trans h,e⟩

variable [Fintype I] [DecidableEq I]

theorem claim_le {X : Based ι} (p : ι → E) (S : I → Finset ι)
    (hs : ∀ i, (S i).Nonempty) (t : I → ℕ) (h : target S t ≤ X) :
    ∑ i, (t i : ℝ) * hilbertWidth (S i) (hs i) p ≤ envelope X p :=
  le_csSup (claims_bdd X p) (Or.inr ⟨I,inferInstance,inferInstance,S,hs,t,h,rfl⟩)

theorem envelope_target (p : ι → E) (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (t : I → ℕ) :
    envelope (target S t) p = ∑ i, (t i : ℝ) * hilbertWidth (S i) (hs i) p := by
  obtain ⟨P,hw,_⟩ := hilbert_cuts p
  refine le_antisymm ?_ (claim_le p S hs t le_rfl)
  have h := csSup_le (claims_nonempty _ _) (claims_le (target S t) p P hw)
  rw [P.labels_value] at h
  simpa only [← hw] using h

#print axioms envelope_mono
#print axioms envelope_target
end ATG.Geo
