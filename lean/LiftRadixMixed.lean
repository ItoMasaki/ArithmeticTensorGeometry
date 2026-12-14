import LiftRadixHigh

/-! Combine the high-position expansion with the recursive certificate.
Only histories below the cutoff pay an absolute error. -/
noncomputable section
namespace ATG.Radix
open Finset Budget

variable {I : Type} [Fintype I] [DecidableEq I] {D M q : ℕ}

def survivors (I : Type) [Fintype I] [DecidableEq I] (M q : ℕ) :=
  univ.filter (fun p : I → Fin (M+2) => degree q p < M)

theorem combineHigh (B : Budget I) (hd : 2 ≤ B.D) (q : ℕ) (Z P : I → ℤ)
    (ε : ℝ) (build : ∀ (t : Finset I) (d : ℕ) (u : ℤ), t.card*q ≤ d → d < B.M →
      |u| ≤ (B.D : ℤ)^t.card →
      B.Cert ((B.D : ℝ)^(d : ℤ) * u * ∏ i ∈ tᶜ, (Z i : ℝ)) ε) :
    B.Cert (∏ i, ((Z i : ℝ) + (B.D : ℝ)^q * P i))
      ((survivors I B.M q).card * ε) := by
  obtain ⟨a,ha,eq⟩ := highExpand hd B.M q Z P
  let U := fun p : I → Fin (B.M+2) => ∏ i ∈ activePos p, coeff (Z i) (a i) (p i)
  let f := fun p : I → Fin (B.M+2) => (B.D : ℤ)^degree q p *
    (U p * ∏ i ∈ (activePos p)ᶜ, Z i)
  have cast : (∏ i, ((Z i : ℝ) + (B.D : ℝ)^q * P i)) = ∑ p, (f p : ℝ) := by
    rw [← Int.cast_sum]
    change _ = ((∑ p, f p : ℤ) : ℝ)
    rw [show (∑ p, f p) = _ from eq.symm]
    push_cast
    rfl
  rw [cast,← sum_filter_add_sum_filter_not univ (fun p => degree q p < B.M)
    (fun p => (f p : ℝ))]
  have kept : B.Cert (∑ p ∈ survivors I B.M q, (f p : ℝ)) ((survivors I B.M q).card * ε) := by
    apply certSum
    intro p hp
    have live := (mem_filter.mp hp).2
    obtain ⟨count,bound⟩ := highBounds p Z a ha live
    have cert := build (activePos p) (degree q p) (U p) count live bound
    rw [zpow_natCast,mul_assoc] at cert
    unfold f
    rw [Int.cast_mul,Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_natCast]
    simpa only [U,Int.cast_prod] using cert
  have gone : B.Cert (∑ p : I → Fin (B.M+2) with ¬degree q p < B.M, (f p : ℝ)) 0 := by
    have cert : ∀ p : I → Fin (B.M+2), ¬degree q p < B.M → B.Cert (f p : ℝ) 0 := by
      intro p hp
      have div : (B.D : ℤ)^B.M ∣ f p :=
        dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt hp)) _
      obtain ⟨z,hz⟩ := div
      rw [hz,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
      exact lattice z
    simpa only [mul_zero] using certSum
      (univ.filter (fun p : I → Fin (B.M+2) => ¬degree q p < B.M))
      (fun p => (f p : ℝ)) (fun p hp => cert p (mem_filter.mp hp).2)
  simpa only [add_zero] using kept.add gone

omit [Fintype I] [DecidableEq I] in
theorem widen {B B' : Budget I} {y ε : ℝ} (cert : B.Cert y ε)
    (eqD : B.D = B'.D) (eqM : B.M = B'.M) (eqN : B.N = B'.N)
    (lo : B'.lo ≤ B.lo) (hi : B.hi ≤ B'.hi) (cap : B.cap ≤ B'.cap)
    (cut : B.cut ≤ B'.cut) : B'.Cert y ε := by
  obtain ⟨z,ls,h,e⟩ := cert
  refine ⟨z,ls,fun l hl => ?_,?_⟩
  · obtain ⟨a,b,c,d⟩ := h l hl
    exact ⟨lo.trans a,b.trans hi,c.trans cap,d.trans cut⟩
  · have eq : B.eval = B'.eval := by funext l; simp [eval,term,eqD,eqN]
    rwa [eqD,eqM,eq] at e

#print axioms combineHigh
end ATG.Radix
