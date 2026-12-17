import GeoGramFull

/-! Compact normalized four-point realizations. Translation fixes the
anchor and positive dilation fixes the full Gaussian width. -/
noncomputable section
namespace ATG.Geo
open Finset

abbrev GramPoint := EuclideanSpace ℝ (Fin 3)

def gramUnit : Set (Fin 4 → GramPoint) :=
  {p | p 0 = 0 ∧ gaussianWidth univ univ_nonempty p = 1}

theorem gaussian_width_continuous (s : Finset (Fin 4)) (hs : s.Nonempty) :
    Continuous (fun p : Fin 4 → GramPoint => gaussianWidth s hs p) := by
  apply LipschitzWith.continuous (K := s.card)
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Real.dist_eq]
  refine ((gaussian_geometry s hs).2.2.2 p q).trans ?_
  simpa using sum_le_sum (s := s) (fun i _ => dist_le_pi_dist p q i)

theorem gramUnit_dist_le {p : Fin 4 → GramPoint} (hp : p ∈ gramUnit) (i j : Fin 4) :
    dist (p i) (p j) ≤ 1 := by
  obtain ⟨P,w,d⟩ := gaussian_cuts p
  rw [← d,← hp.2,← w]
  exact width_mono P.w P.nn (subset_univ _)

theorem gramUnit_compact : IsCompact gramUnit := by
  have closed : IsClosed gramUnit :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (gaussian_width_continuous univ univ_nonempty) continuous_const)
  refine (isCompact_closedBall (0 : Fin 4 → GramPoint) 1).of_isClosed_subset closed ?_
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simpa only [hp.1,dist_zero_right] using gramUnit_dist_le hp i 0

theorem gramUnit_normalize (P : Cuts (Fin 4)) (full : GramFull P)
    (pos : 0 < width P.w univ) :
    ∃ p ∈ gramUnit, ∀ s hs, width P.w s = width P.w univ * gaussianWidth s hs p := by
  obtain ⟨q,w⟩ := (gram_full_iff P).mp full
  let p := (width P.w univ)⁻¹ • (fun i => q i + -q 0)
  have scaled (s : Finset (Fin 4)) (hs : s.Nonempty) :
      gaussianWidth s hs p = (width P.w univ)⁻¹ * width P.w s := by
    obtain ⟨_,translate,dilate,_⟩ := gaussian_geometry (E := GramPoint) s hs
    rw [w s hs,hilbert_realization s hs q q (fun _ _ => rfl)]
    unfold p
    rw [dilate _ _ (inv_pos.mpr pos).le,translate]
  refine ⟨p,⟨by simp [p],?_⟩,?_⟩
  · rw [scaled,inv_mul_cancel₀ pos.ne']
  · intro s hs
    rw [scaled,mul_inv_cancel_left₀ pos.ne']

theorem gramUnit_nonempty : gramUnit.Nonempty := by
  obtain ⟨v,hv⟩ := exists_ne (0 : GramPoint)
  let q (i : Fin 4) := if i = 0 then 0 else v
  obtain ⟨P,w,d⟩ := hilbert_cuts q
  have pos : 0 < width P.w {1,0} := by
    rw [d,dist_pos]
    simpa [q] using hv
  obtain ⟨p,hp,_⟩ := gramUnit_normalize P (gram_full_of_hilbert P q w)
    (pos.trans_le (width_mono P.w P.nn (subset_univ _)))
  exact ⟨p,hp⟩

#print axioms gaussian_width_continuous
#print axioms gramUnit_dist_le
#print axioms gramUnit_compact
#print axioms gramUnit_normalize
#print axioms gramUnit_nonempty
end ATG.Geo
