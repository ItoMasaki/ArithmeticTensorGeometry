import GeoFlat
import LiftTailSpectrum

/-! Discharge both the geometric Flat and lifting hypotheses for
supports crossing one common cut, with the concrete full spectrum. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Ordinary Filter Asymptotics

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype I] [DecidableEq I] [Nonempty I] [RCLike K]
    {S : I → Finset ι} {D : ℕ} {delta : ℝ}
    {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis}

theorem cut_ordinary (active : Active K S) (L : Finset ι)
    (cross : ∀ i, Cross L (S i)) (hdelta : 0 < delta)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound (spectrum K S active) (fun _ => delta) (Y m) (c m))
    (err : ∀ r : ℝ, 0 < r → ∀ᶠ m in atTop, ∀ u,
      ‖((labels S (d m)).entries u : K) - Y m u‖ ≤ Real.exp (-r * n m)) :
    (fun m => max 0 ((∑ i, bits (d m i) * delta) - c m))
      =o[atTop] (fun m => (n m : ℝ)) :=
  Precision.ordinary (crossingFlat S L cross hdelta) (diagonal_ordinary K active 2)
    (fun _ => hdelta) hdelta grow hd growth hc bound err

theorem cut_divisible (active : Active K S) (L : Finset ι)
    (cross : ∀ i, Cross L (S i)) (hdelta : 0 < delta) (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound (spectrum K S active) (fun _ => delta) (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * delta) -
      (c m + bits (2+h m) * delta))) =o[atTop] (fun m => (n m : ℝ)) :=
  Precision.divisible (crossingFlat S L cross hdelta) (fun e => diagonal_grid active base e)
    (fun _ => hdelta) hdelta base even grow hd growth hc bound fast err

#print axioms cut_ordinary
#print axioms cut_divisible
end ATG.Geo
