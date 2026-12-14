import FluxLimit
import FluxCapacity

/-! Uniform control of the width loss and the asymptotic boundary bound.
The geometric data are fixed as the bit counts grow. -/
noncomputable section
namespace ATG.Flux
open MeasureTheory Filter Finset ATG.Boundary.Lattice
open scoped Topology

variable {D P J : Type} [MeasurableSpace D] {μ : Measure D} [Fintype P] [Nonempty P]

/-- Pole and terminal projections. A tie on a null set is harmless. -/
structure Geometry (μ : Measure D) (P J : Type) where
  pole : D → P → ℝ
  terminal : J → D → ℝ
  pick : D → P
  reads : J → P → Bool
  hv : ∀ i, Integrable (fun d => pole d i) μ
  hx : ∀ j, Integrable (terminal j) μ
  best : ∀ᵐ d ∂μ, ∀ q, q ≠ pick d → pole d q < pole d (pick d)
  high : ∀ j, ∀ᵐ d ∂μ, terminal j d ≤ pole d (pick d)

namespace Geometry
variable (G : Geometry μ P J)

def width := ∫ d, peak (G.pole d) ∂μ

def copyCost (j : J) (H : ℕ) :=
  ∫ d, increment (G.reads j) (G.pole d) (G.terminal j d) H ∂μ

def limiting (j : J) (d : D) :=
  limitCost (G.reads j) (G.pole d) (G.terminal j d) (G.pick d)

theorem limit_leg (j : J) :
    Integrable (G.limiting j) μ ∧
      Tendsto (G.copyCost j) atTop (𝓝 (∫ d, G.limiting j d ∂μ)) :=
  width_limit _ _ _ _ G.hv (G.hx j) G.best (G.high j)

variable [Fintype J]

omit [Fintype P] [Nonempty P] in
def flux (r : J → ℝ) :=
  ∫ d, ∑ j, if G.reads j (G.pick d) then r j * G.terminal j d else 0 ∂μ

def charge (r : J → ℝ) (H : ℕ) := ∑ j, r j * G.copyCost j H

/-- The limiting charge is the pole width times the common capacity
minus the original boundary flux. -/
theorem total_limit (r : J → ℝ) (a : ℝ)
    (cap : ∀ p, ∑ j, (if G.reads j p then r j else 0) = a) :
    ∑ j, r j * (∫ d, G.limiting j d ∂μ) = G.width*a - G.flux r := by
  have hi (j : J) (_ : j ∈ univ) : Integrable (fun d => r j * G.limiting j d) μ :=
    (G.limit_leg j).1.const_mul _
  have hp : Integrable (fun d => peak (G.pole d)) μ :=
    integrable_max univ_nonempty (fun i d => G.pole d i) (fun i _ => G.hv i)
  have eq (d : D) : (∑ j, if G.reads j (G.pick d) then r j * G.terminal j d else 0) =
      peak (G.pole d) * a - ∑ j, r j * G.limiting j d := by
    rw [← cap (G.pick d), mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold limiting limitCost
    split <;> ring
  unfold flux width
  simp_rw [eq]
  rw [integral_sub (hp.mul_const a) (integrable_finset_sum _ hi), integral_mul_const,
    integral_finset_sum _ hi, sub_sub_cancel]
  simp_rw [integral_const_mul]

/-- Choose H once for the whole sequence, before the volume scale N.
No rate of separation from chamber walls is required. -/
theorem uniform_charge {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ H in atTop, ∀ (r : J → ℝ) (a : ℝ), (∀ j, 0 ≤ r j) →
      (∀ p, ∑ j, (if G.reads j p then r j else 0) = a) →
      |G.charge r H - (G.width*a - G.flux r)| ≤ δ * ∑ j, r j := by
  have h : ∀ᶠ H in atTop, ∀ j, |G.copyCost j H - ∫ d, G.limiting j d ∂μ| ≤ δ := by
    rw [Filter.eventually_all]
    intro j
    filter_upwards [(Metric.tendsto_nhds.mp (G.limit_leg j).2 δ hd)] with H hh
    exact (Real.dist_eq _ _ ▸ hh : |G.copyCost j H - ∫ d, G.limiting j d ∂μ| < δ).le
  filter_upwards [h] with H hH r a hr cap
  rw [← G.total_limit r a cap, charge, ← sum_sub_distrib, mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hr j), mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hH j) (hr j)

#print axioms uniform_charge

open Asymptotics ATG.Boundary

/-- The upper budgets are adjusted by the value of returned catalysts.
An outer diagonal comparison charges the same catalysts on both sides.
These are spectral inputs, not conclusions of the geometric calculation. -/
structure Preparation (scale : ℕ → ℕ) (r : ℕ → J → ℝ) (a M : ℕ → ℝ) where
  replica : ℕ → ℕ → ℝ → Prop
  diagonal : ℕ → ℕ → ℝ → Prop
  midpoint : ∀ H : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
    ∃ c, replica H N c ∧ c ≤ (H*G.width*a N + M N) + η*scale N
  copy : ∀ H : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ c, replica H N c →
    ∃ u, diagonal H N u ∧ u ≤ c + G.charge (r N) H + η*scale N
  converse : ∀ H : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ u, diagonal H N u →
    ((H:ℝ)+1)*G.width*a N ≤ u + η*scale N

/-- The positive deficit is little-o of the supplied scale sequence.
H is chosen once, independent of the sequence index. -/
theorem boundary_flux {scale : ℕ → ℕ} {r : ℕ → J → ℝ} {a M : ℕ → ℝ}
    (hr : ∀ N j, 0 ≤ r N j)
    (cap : ∀ N p, ∑ j, (if G.reads j p then r N j else 0) = a N)
    (growth : (fun N => ∑ j, r N j) =O[atTop] (fun N : ℕ => (scale N:ℝ)))
    (prep : G.Preparation scale r a M) :
    (fun N => max 0 (G.flux (r N) - M N)) =o[atTop] (fun N : ℕ => (scale N:ℝ)) := by
  obtain ⟨K,hK,hbits⟩ := growth.exists_pos
  rw [isLittleO_iff]
  intro ε hε
  let η := ε/4
  have he : 0 < η := by unfold η; positivity
  obtain ⟨H,hH⟩ := (G.uniform_charge (div_pos he hK)).exists
  filter_upwards [hbits.bound, prep.midpoint H η he, prep.copy H η he,
    prep.converse H η he] with N hN mid cp diag
  obtain ⟨c,hc,hc'⟩ := mid
  obtain ⟨u,hu,hu'⟩ := cp c hc
  have hd := diag u hu
  have hn := Nat.cast_nonneg (α := ℝ) (scale N)
  have hsum : 0 ≤ ∑ j, r N j := sum_nonneg fun j _ => hr N j
  rw [Real.norm_eq_abs, abs_of_nonneg hsum, Real.norm_eq_abs, abs_of_nonneg hn] at hN
  have slack := (le_abs_self _).trans ((hH (r N) (a N) (hr N) (cap N)).trans
    (mul_le_mul_of_nonneg_left hN (div_pos he hK).le))
  rw [← mul_assoc, div_mul_cancel₀ _ hK.ne'] at slack
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs, abs_of_nonneg hn]
  refine max_le (by positivity) ?_
  unfold η at hc' hu' hd slack
  linarith only [hc', hu', hd, slack]

/-- Dimensions and the bijective projections supply all capacity identities. -/
theorem boundary_flux_of_projection {scale : ℕ → ℕ} (A : ℕ → J → Type) [∀ N j, Fintype (A N j)]
    [∀ N j, Nonempty (A N j)] (S : ℕ → Type) [∀ N, Fintype (S N)]
    (proj : ∀ N p, S N ≃ Incoming (A N) G.reads p) (M : ℕ → ℝ)
    (growth : (fun N => ∑ j, bits (A N j)) =O[atTop] (fun N : ℕ => (scale N:ℝ)))
    (prep : G.Preparation scale (fun N j => bits (A N j)) (fun N => bits (S N)) M) :
    (fun N => max 0 (G.flux (fun j => bits (A N j)) - M N)) =o[atTop]
      (fun N : ℕ => (scale N:ℝ)) :=
  G.boundary_flux (fun N j => bits_nonneg (A N j))
    (fun N => capacity (A N) G.reads (proj N)) growth prep

#print axioms boundary_flux_of_projection
end Geometry
end ATG.Flux
