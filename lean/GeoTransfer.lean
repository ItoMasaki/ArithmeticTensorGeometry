import GeoExtension
import LiftTailSpectrum

/-! The high-precision bound only needs one of the two tests for
extending the prescribed geometric prices to a Flat. -/
noncomputable section
namespace ATG.Geo.Cuts
open ATG.ModOrder ATG.Precision ATG.Ordinary Filter Asymptotics Finset

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype I] [DecidableEq I] [Nonempty I] [RCLike K]
    {S : I → Finset ι} {D : ℕ} {P : Cuts ι}
    {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis}

theorem high_precision (active : Active K S) (test : P.TargetTest S)
    (hw : ∀ i, 0 < width P.w (S i)) (hdelta : 0 < width P.w univ)
    (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m)
    (bound : ∀ m, SpectralBound (spectrum K S active) (fun i => width P.w (S i)) (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width P.w (S i)) -
      (c m + bits (2+h m) * width P.w univ))) =o[atTop] (fun m => (n m : ℝ)) := by
  refine high_precision_of_tests (selector := true) (lattice := true) (h := h)
    (width P.w univ * bits (Fintype.card I)) ?_
    (fun u _ t x k b => diagonal_grid active base even t x k b (fun m => h (u m)))
    hw hdelta base grow hd growth hc bound
    (RatedNoise.eventually_noise (Y := fun m => (labels S (d m)).entries) base fast err)
  intro t x k rel
  have h := test t x k rel
  rw [quoteSupply,sumPrice,if_neg hdelta.ne'] at h
  obtain ⟨i,hi⟩ := supply_cost (fun j => width P.w (S j)) x _ hdelta
  exact ⟨i,h.trans (add_le_add hi le_rfl)⟩

#print axioms high_precision
end ATG.Geo.Cuts
