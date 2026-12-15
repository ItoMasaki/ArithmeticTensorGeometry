import GeoEnvelope
import GeoSpan

/-! Geometric laws for a fixed based tensor, across all real inner
product spaces. We only use membership in the modular order to define
the set of obtainable targets. This set does not vary with placement. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {ι E F : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem envelope_congr (X : Based ι) (p : ι → E) (q : ι → F)
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) : envelope X p = envelope X q := by
  have e : claims X p = claims X q := by
    ext r
    simp only [claims,Set.mem_setOf_eq,hilbert_congr _ _ p q h]
  exact congrArg sSup e

theorem envelope_translate (X : Based ι) (p : ι → E) (v : E) :
    envelope X (fun i => p i + v) = envelope X p :=
  envelope_congr X _ _ (fun _ _ => dist_add_right _ _ _)

variable [Nonempty ι]

theorem envelope_convex (X : Based ι) : ConvexOn ℝ Set.univ (envelope X (E := E)) := by
  refine ⟨convex_univ,fun p _ q _ a b ha hb hab => ?_⟩
  rw [smul_eq_mul,smul_eq_mul]
  refine csSup_le (claims_nonempty _ _) ?_
  rintro r (rfl | ⟨J,fin,dec,S,hs,t,h,rfl⟩)
  · exact add_nonneg (mul_nonneg ha (envelope_nonneg X p)) (mul_nonneg hb (envelope_nonneg X q))
  · refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (claim_le p S hs t h) ha)
      (mul_le_mul_of_nonneg_left (claim_le q S hs t h) hb))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have e := (hilbert_geometry (S i) (hs i)).1.2 (Set.mem_univ p) (Set.mem_univ q) ha hb hab
    rw [smul_eq_mul,smul_eq_mul] at e
    refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (t i))).trans_eq ?_
    ring

theorem envelope_smul (X : Based ι) (p : ι → E) (a : ℝ) (ha : 0 ≤ a) :
    envelope X (a • p) = a * envelope X p := by
  have scale (s : Finset ι) (hs : s.Nonempty) :
      hilbertWidth s hs (a • p) = a * hilbertWidth s hs p :=
    (hilbert_geometry s hs).2.2.1 p a ha
  refine le_antisymm (csSup_le (claims_nonempty _ _) ?_) ?_
  · rintro r (rfl | ⟨J,fin,dec,S,hs,t,h,rfl⟩)
    · exact mul_nonneg ha (envelope_nonneg X p)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (claim_le p S hs t h) ha)
      rw [mul_sum]
      exact sum_le_sum fun i _ => by rw [scale,mul_left_comm]
  · rcases ha.eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact envelope_nonneg _ _
    refine (le_div_iff₀' h).mp (csSup_le (claims_nonempty _ _) ?_)
    rintro r (rfl | ⟨J,fin,dec,S,hs,t,hx,rfl⟩)
    · exact div_nonneg (envelope_nonneg _ _) ha
    · refine (le_div_iff₀' h).mpr (le_trans ?_ (claim_le (a • p) S hs t hx))
      rw [mul_sum]
      exact sum_le_sum fun i _ => by rw [scale,mul_left_comm]

theorem envelope_wire (p : ι → E) (i j : ι) :
    envelope (target (fun _ : Unit => {i,j}) (fun _ => 1)) p = dist (p i) (p j) := by
  obtain ⟨P,hw,e⟩ := hilbert_cuts p
  rw [envelope_target p _ (fun _ => by simp)]
  simp [← hw,e]

#print axioms envelope_congr
#print axioms envelope_convex
#print axioms envelope_smul
#print axioms envelope_wire
end ATG.Geo
