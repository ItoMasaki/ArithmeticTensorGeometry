import GeoGramFull
import GeoGramInterval

/-! There is exactly one geometric full width at a realizable distance
table, even when the interval of possible cut widths is nontrivial. -/
namespace ATG.Geo
open Finset

variable {D : Fin 4 → Fin 4 → ℝ}

/-- Once distances and total width are supplied, all seven unoriented
masses are fixed. Relabeling gives every singleton and balanced cut. -/
theorem cut_masses_inverse (P : Cuts (Fin 4)) (e : Equiv.Perm (Fin 4)) :
    quadMass P {e 0} = width P.w univ -
      (cutDistance P (e 1) (e 2) + cutDistance P (e 1) (e 3) + cutDistance P (e 2) (e 3))/2 ∧
    quadMass P {e 0,e 1} =
      (cutDistance P (e 0) (e 2) + cutDistance P (e 1) (e 3) +
       cutDistance P (e 0) (e 3) + cutDistance P (e 1) (e 2))/2 - width P.w univ := by
  obtain ⟨w,_,d23,d02,d13,d03,d12⟩ := quad_profile P e
  unfold cutDistance
  constructor <;> linarith only [w,d23,d02,d13,d03,d12]

theorem unique_geometric_width (realized : RealizableIn D 3) :
    ∃! δ : ℝ, ∃ P : Cuts (Fin 4), cutDistance P = D ∧ width P.w univ = δ ∧ GramFull P := by
  obtain ⟨p,hp⟩ := realized
  obtain ⟨P,w,d⟩ := hilbert_cuts p
  refine ⟨hilbertWidth univ univ_nonempty p,
    ⟨P,funext fun i => funext fun j => (d i j).trans (hp i j).symm,
      w _ _,gram_full_of_hilbert P p w⟩,?_⟩
  rintro _ ⟨Q,pairs,rfl,full⟩
  obtain ⟨q,hq⟩ := (gram_full_iff Q).mp full
  obtain ⟨eq,total⟩ := (cut_hilbert_widths_iff Q q).mp hq
  rw [pairs] at eq
  exact total.trans (hilbert_congr _ _ q p (fun i j => (eq i j).symm.trans (hp i j)))

/-- A collapsed interval forces the correct scale as soon as the
pairs pass the Gram test. -/
theorem gram_full_of_collapsed (P : Cuts (Fin 4))
    (det : 0 ≤ (distanceGram (cutDistance P)).det)
    (tight : cutWidthLower (cutDistance P) = cutWidthUpper (cutDistance P)) :
    GramFull P := by
  obtain ⟨δ,⟨Q,pairs,total,full⟩,_⟩ :=
    unique_geometric_width ((cut_realizable_iff P).mpr det)
  have bounds := cut_width_interval (cutDistance_data P)
  have a := (bounds _).mp ⟨P,rfl,rfl⟩
  have b := (bounds δ).mp ⟨Q,pairs,total⟩
  obtain ⟨q,w⟩ := (gram_full_iff Q).mp full
  obtain ⟨eq,scale⟩ := (cut_hilbert_widths_iff Q q).mp w
  rw [pairs] at eq
  apply gram_full_of_hilbert P q
  exact (cut_hilbert_widths_iff P q).mpr
    ⟨eq,(show width P.w univ = width Q.w univ by linarith only [a.1,a.2,b.1,b.2,tight,total]).trans scale⟩

#print axioms cut_masses_inverse
#print axioms unique_geometric_width
#print axioms gram_full_of_collapsed
end ATG.Geo
