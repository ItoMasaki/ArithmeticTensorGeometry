import GeoThreeFlat

/-! The extremal evaluations describe all possible values at any one
tensor. At zero width every common evaluation is identically zero. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Finset ι → ℝ} {P : Cuts ι}

theorem OrderedPrices.between (h : OrderedPrices W) (H : Based ι → ℝ) :
    CommonFlat W H ↔ Monotone H ∧ commonLower W ≤ H ∧ H ≤ commonUpper W := by
  constructor
  · intro f
    exact ⟨f.mono,h.least.2 f,h.greatest.2 f⟩
  · rintro ⟨mono,lo,hi⟩
    refine ⟨mono,fun X => (h.lower_flat.nonneg X).trans (lo X),?_⟩
    intro X r p
    exact le_antisymm ((hi X).trans_eq (h.upper_flat.exact_price p))
      ((h.lower_flat.exact_price p).symm.trans_le (lo X))

/-- Any price in the interval can be realized while keeping the
prescribed laws on *all* families at once. -/
theorem OrderedPrices.attainable (h : OrderedPrices W) (X : Based ι) (r : ℝ) :
    (∃ H, CommonFlat W H ∧ H X = r) ↔ r ∈ Set.Icc (commonLower W X) (commonUpper W X) := by
  constructor
  · rintro ⟨H,f,rfl⟩
    exact ⟨h.least.2 f X,h.greatest.2 f X⟩
  · rintro ⟨lo,hi⟩
    let H (Y : Based ι) := max (commonLower W Y) (min r (commonUpper W Y))
    refine ⟨H,(h.between H).mpr ⟨?_,fun _ => le_max_left _ _,?_⟩,?_⟩
    · exact fun _ _ le => max_le_max (h.lower_flat.mono le)
        (min_le_min le_rfl (h.upper_flat.mono le))
    · exact fun Y => max_le (h.least.2 h.upper_flat Y) (min_le_right _ _)
    · exact (congrArg (max (commonLower W X)) (min_eq_left hi)).trans (max_eq_right lo)

/-- Unlike the raw cut sum, the lower evaluation realizes the nonlinear
supply prices. It stays below the cut sum on every tensor. -/
theorem Cuts.commonLower_le_value (P : Cuts ι) : commonLower (width P.w) ≤ P.value := by
  intro X
  refine csSup_le (lowerPrices_nonempty _ X) ?_
  rintro r (rfl|⟨Y,p,le⟩)
  · exact P.nonnegative X
  · exact (Cuts.prescribed_le_value p).trans (P.mono le)

theorem Cuts.commonLower_le_adjusted {I : Type} [Fintype I] [Nonempty I]
    (single : P.SingletonCuts) (S : I → Finset ι) :
    commonLower (width P.w) ≤ P.adjusted S := by
  intro X
  apply le_csInf (show (P.offers S X).Nonempty from ⟨_,Or.inl rfl⟩)
  rintro r (rfl|⟨x,k,le,rfl⟩)
  · exact P.commonLower_le_value X
  · have flat := (Cuts.ordered_prices single).lower_flat
    exact (flat.mono le).trans_eq (flat.on_supply S x k)

theorem CommonFlat.zero_of_total {H : Based ι → ℝ} (h : CommonFlat (width P.w) H)
    (zero : width P.w univ = 0) : H = fun _ => 0 := by
  funext X
  obtain ⟨I,fin,ne,S,x,k,le⟩ := supply_cover X
  have hi := h.mono le
  rw [h.on_supply] at hi
  exact le_antisymm (by simpa [sumPrice,Cuts.width_of_zero_total zero] using hi) (h.nonneg X)

#print axioms OrderedPrices.between
#print axioms OrderedPrices.attainable
#print axioms Cuts.commonLower_le_value
#print axioms Cuts.commonLower_le_adjusted
#print axioms CommonFlat.zero_of_total
end ATG.Geo
