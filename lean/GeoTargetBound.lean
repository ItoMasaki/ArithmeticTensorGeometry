import GeoTarget
import GeoTransfer
import GeoHilbert

/-! Mixed-error bounds for arbitrary ranges on the line and arbitrary
Hilbert star lengths. The full range or full Hilbert width prices the
selector. No flat hypothesis is needed in either case. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Ordinary Finset Filter Asymptotics

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype I] [DecidableEq I] [Nonempty I] [RCLike K]
    {D : ℕ} {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}

def lineRange (z : ι → ℝ) (s : Finset ι) (hs : s.Nonempty) : ℝ :=
  s.sup' hs z - s.inf' hs z

theorem line_bound {S : I → Finset ι} {Y : ∀ m, Data K (labels S (d m)).axis}
    (active : Active K S) (z : ι → ℝ) (hs : ∀ i, (S i).Nonempty)
    (hw : ∀ i, 0 < lineRange z (S i) (hs i)) (hp : 0 < lineRange z univ univ_nonempty)
    (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m)
    (bound : ∀ m, SpectralBound (spectrum K S active)
      (fun i => lineRange z (S i) (hs i)) (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * lineRange z (S i) (hs i)) -
      (c m + bits (2+h m) * lineRange z univ univ_nonempty))) =o[atTop] (fun m => (n m : ℝ)) := by
  have widths (i) : width (line z).w (S i) = lineRange z (S i) (hs i) :=
    line_width z _ (hs i)
  have total : width (line z).w univ = lineRange z univ univ_nonempty :=
    line_width z _ univ_nonempty
  simp only [← widths,← total] at hw hp bound ⊢
  exact Cuts.high_precision active (line_target z S hs hp) hw hp base even
    grow hd growth hc bound fast err

theorem star_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (a : ι) (b : I → ι)
    {Y : ∀ m, Data K (labels (fun i => {a,b i}) (d m)).axis}
    (active : Active K (fun i => {a,b i}))
    (hw : ∀ i, 0 < dist (p a) (p (b i))) (hp : 0 < hilbertWidth univ univ_nonempty p)
    (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m)
    (bound : ∀ m, SpectralBound (spectrum K (fun i => {a,b i}) active)
      (fun i => dist (p a) (p (b i))) (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels (fun i => {a,b i}) (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * dist (p a) (p (b i))) -
      (c m + bits (2+h m) * hilbertWidth univ univ_nonempty p))) =o[atTop] (fun m => (n m : ℝ)) := by
  obtain ⟨P,w,pair⟩ := hilbert_cuts p
  simp only [← pair,← w univ univ_nonempty] at hw hp bound ⊢
  exact Cuts.high_precision active (star_target P hp a b) hw hp base even
    grow hd growth hc bound fast err

#print axioms line_bound
#print axioms star_bound
end ATG.Geo
