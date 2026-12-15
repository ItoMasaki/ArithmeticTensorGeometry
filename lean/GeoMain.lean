import GeoInvariant
import GeoTransport
import GeoHull
import GeoExtreme
import GeoTransfer
import GeoBound

/-! Normalized Hilbert widths in the arithmetic interface. The exact
extension criterion is at scale equal to the width of the full set. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Ordinary Finset Filter Asymptotics

variable {ι I E : Type} [Fintype ι] [DecidableEq ι]
    [Fintype I] [DecidableEq I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Least nonnegative monotone with the prescribed values on all
finite products of shared bits on this set of sites. -/
theorem envelope_le (p : ι → E) (H : Based ι → ℝ) (hm : Monotone H)
    (hn : ∀ X, 0 ≤ H X)
    (he : ∀ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (S : J → Finset ι)
      (hs : ∀ i, (S i).Nonempty) (t : J → ℕ),
      H (target S t) = ∑ i, (t i : ℝ) * hilbertWidth (S i) (hs i) p)
    (X : Based ι) : envelope X p ≤ H X := by
  refine csSup_le (claims_nonempty X p) ?_
  rintro r (rfl | ⟨J,fin,dec,S,hs,t,h,rfl⟩)
  · exact hn X
  · rw [← he J fin dec S hs t]
    exact hm h

variable [Nonempty ι]

theorem envelope_triangle (p : ι → E) (i j k : ι) :
    2 * envelope (target (fun _ : Unit => {i,j,k}) (fun _ => 1)) p =
      dist (p i) (p j) + dist (p j) (p k) + dist (p k) (p i) := by
  obtain ⟨P,hw,e⟩ := hilbert_cuts p
  rw [envelope_target p _ (fun _ => by simp)]
  simp only [← hw, Fintype.sum_unique, Nat.cast_one, one_mul,width_triple,e]

theorem hilbert_flat_iff (p : ι → E) (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (hp : 0 < hilbertWidth univ univ_nonempty p) :
    let W := fun i => hilbertWidth (S i) (hs i) p
    let δ := hilbertWidth univ univ_nonempty p
    let R := fun x k => sumPrice W x δ + (k : ℕ) * δ
    (∃ F : Flat S W δ, F.scale = δ) ↔
      (∀ t x k, target S t ≤ supply S x k → ∑ i, (t i : ℝ)*W i ≤ R x k) ∧
      (∀ x k y j, supply S x k ≤ supply S y j → R x k ≤ R y j) := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  have v : (fun i => width P.w (S i)) = fun i => hilbertWidth (S i) (hs i) p :=
    funext fun i => w _ _
  dsimp only
  rw [← v,← w univ univ_nonempty]
  simp only [← w] at hp ⊢
  exact P.flat_iff (S := S) hp

theorem hilbert_extreme (p : ι → E) (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (hp : 0 < hilbertWidth univ univ_nonempty p)
    (extreme : ∀ i, hilbertWidth (S i) (hs i) p = 0 ∨
      hilbertWidth (S i) (hs i) p = hilbertWidth univ univ_nonempty p) :
    ∃ F : Flat S (fun i => hilbertWidth (S i) (hs i) p) (hilbertWidth univ univ_nonempty p),
      F.scale = hilbertWidth univ univ_nonempty p := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  have v : (fun i => width P.w (S i)) = fun i => hilbertWidth (S i) (hs i) p :=
    funext fun i => w _ _
  rw [← v,← w univ univ_nonempty]
  simp only [← w] at hp extreme
  exact P.extreme_flat S hp extreme

variable {K : Type} [RCLike K] {S : I → Finset ι} {D : ℕ}
    {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis}

theorem full_width_bound [Nontrivial ι] (active : Active K S)
    (p : ι → E) (hs : ∀ i, (S i).Nonempty) (hp : 0 < hilbertWidth univ univ_nonempty p)
    (full : ∀ i, hilbertWidth (S i) (hs i) p = hilbertWidth univ univ_nonempty p)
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
      (c m + bits (2+h m) * hilbertWidth univ univ_nonempty p))) =o[atTop] (fun m => (n m : ℝ)) := by
  obtain ⟨F,_⟩ := hilbert_extreme p S hs hp (fun i => Or.inr (full i))
  exact ATG.Lift.mixed_divisible F (spectralComparison K active)
    (fun i => (full i).symm ▸ hp) hp base even grow hd growth hc bound fast err

#print axioms envelope_le
#print axioms envelope_triangle
#print axioms hilbert_flat_iff
#print axioms hilbert_extreme
#print axioms full_width_bound
end ATG.Geo
