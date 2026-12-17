import GeoGramScale

/-! A tight triangle fixes the full width even for an arbitrary cut
measure. This includes repeated sites and collinear triples. -/
namespace ATG.Geo
open Finset

private theorem order_three {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ e : Equiv.Perm (Fin 4), e 0 = k ∧ e 1 = i ∧ e 2 = j := by
  let p := Equiv.swap (0 : Fin 4) k
  let q := p.trans (Equiv.swap (p 1) i)
  have p0 : p 0 = k := Equiv.swap_apply_left _ _
  have q0 : q 0 = k := by
    rw [show q 0 = Equiv.swap (p 1) i (p 0) from rfl,
      Equiv.swap_apply_of_ne_of_ne (p.injective.ne (by decide)) (by rw [p0]; exact ik.symm),p0]
  have q1 : q 1 = i := Equiv.swap_apply_left _ _
  refine ⟨q.trans (Equiv.swap (q 2) j),?_,?_,Equiv.swap_apply_left _ _⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (q.injective.ne (by decide))
      (by rw [q0]; exact jk.symm),q0]
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (q.injective.ne (by decide))
      (by rw [q1]; exact ij),q1]

private theorem tight_width {D : Fin 4 → Fin 4 → ℝ} (e : Equiv.Perm (Fin 4))
    (h : D (e 0) (e 1) + D (e 0) (e 2) ≤ D (e 1) (e 2))
    (P : Cuts (Fin 4)) (pairs : cutDistance P = D) :
    width P.w univ = (D (e 1) (e 2) + D (e 1) (e 3) + D (e 2) (e 3))/2 := by
  subst D
  have w := (cut_masses_inverse P e).1
  have zero : quadMass P {e 0} = 0 := by
    have t := quad_profile P e
    unfold cutDistance at h
    linarith only [h,t.d01,t.d02,t.d12,quadMass_nonneg P {e 0,e 3},quadMass_nonneg P {e 0}]
  exact sub_eq_zero.mp (w.symm.trans zero)

theorem nonstrict_cut_width (P : Cuts (Fin 4))
    (h : ¬ (∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      cutDistance P i j < cutDistance P i k + cutDistance P k j)) :
    width P.w univ = cutWidthLower (cutDistance P) := by
  push_neg at h
  obtain ⟨i,j,k,ij,ik,jk,h⟩ := h
  obtain ⟨e,ek,ei,ej⟩ := order_three ij ik jk
  have tight : cutDistance P (e 0) (e 1) + cutDistance P (e 0) (e 2) ≤
      cutDistance P (e 1) (e 2) := by
    rw [ek,ei,ej,(cutDistance_data P).symm k i]
    exact h
  have interval := cut_width_interval (cutDistance_data P)
  have bounds := (interval _).mp ⟨P,rfl,rfl⟩
  obtain ⟨Q,pairs,w⟩ := (interval _).mpr ⟨le_rfl,bounds.1.trans bounds.2⟩
  exact (tight_width e tight P rfl).trans ((tight_width e tight Q pairs).symm.trans w)

theorem nonstrict_hilbert_width {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 4 → E)
    (h : ¬ (∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      dist (p i) (p j) < dist (p i) (p k) + dist (p k) (p j))) :
    hilbertWidth univ univ_nonempty p = cutWidthLower (fun i j => dist (p i) (p j)) := by
  obtain ⟨P,w,d⟩ := hilbert_cuts p
  have eq : cutDistance P = fun i j => dist (p i) (p j) := funext fun i => funext (d i)
  rw [← w,← eq]
  exact nonstrict_cut_width P (by rw [eq]; exact h)

#print axioms nonstrict_cut_width
#print axioms nonstrict_hilbert_width
end ATG.Geo
