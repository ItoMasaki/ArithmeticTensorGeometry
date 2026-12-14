import ContinuousFlux
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Increment in support width for the remote-pole construction.
The measure need not be discrete. Tie directions may form a null set. -/
noncomputable section
namespace ATG.Flux
open Finset Filter MeasureTheory ATG.Boundary.Lattice
open scoped Topology

variable {P J D : Type} [Fintype P] [Nonempty P]

def peak (v : P → ℝ) := univ.sup' univ_nonempty v

/-- Difference between the support functions of A ∪ C and A for one leg.
A has projections H v_p + x, C has (H+1) v_p at its readers only. -/
def increment (read : P → Bool) (v : P → ℝ) (x : ℝ) (H : ℕ) :=
  peak fun p => if read p then max 0 (((H:ℝ)+1)*v p - (H*peak v + x)) else 0

def limitCost (read : P → Bool) (v : P → ℝ) (x : ℝ) (winner : P) :=
  if read winner then peak v - x else 0

theorem peak_ge (v : P → ℝ) (p : P) : v p ≤ peak v :=
  le_sup' v (mem_univ p)

theorem peak_eq {v : P → ℝ} {p : P} (h : ∀ q, q ≠ p → v q < v p) : peak v = v p := by
  refine le_antisymm (sup'_le _ _ ?_) (peak_ge _ _)
  intro q _
  by_cases he : q = p
  · rw [he]
  · exact (h q he).le

theorem stable (read : P → Bool) (v : P → ℝ) (x : ℝ) (p : P)
    (h : ∀ q, q ≠ p → v q < v p) (high : x ≤ v p) :
    ∀ᶠ H : ℕ in atTop, increment read v x H = limitCost read v x p := by
  let f := fun (q : P) (H : ℕ) =>
    if read q then max 0 (((H:ℝ)+1)*v q - (H*peak v + x)) else 0
  have heq (H : ℕ) : f p H = limitCost read v x p := by
    simp only [f, limitCost, peak_eq h]
    rw [show ((H:ℝ)+1)*v p - (H*v p+x) = v p-x by ring, max_eq_right (sub_nonneg.mpr high)]
  have hall : ∀ᶠ H : ℕ in atTop, ∀ q, f q H ≤ f p H := by
    rw [Filter.eventually_all]
    intro q
    by_cases eq : q = p
    · exact Eventually.of_forall fun H => by rw [eq]
    have hp := sub_pos.mpr (h q eq)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((v q-x)/(v p-v q)))] with H hH
    have h' := (div_le_iff₀ hp).mp hH
    have hz : ((H:ℝ)+1)*v q - (H*peak v+x) ≤ 0 := by rw [peak_eq h]; linarith
    simp only [f, max_eq_left hz, ite_self]
    split <;> simp
  filter_upwards [hall] with H hH
  rw [← heq H]
  change peak (fun q => f q H) = f p H
  exact le_antisymm (Finset.sup'_le univ_nonempty _ (fun q _ => hH q)) (peak_ge (fun q => f q H) p)

theorem increment_bound (read : P → Bool) (v : P → ℝ) (x : ℝ) (H : ℕ) :
    ‖increment read v x H‖ ≤ |peak v| + |x| := by
  have h : 0 ≤ increment read v x H := by
    obtain ⟨p⟩ := ‹Nonempty P›
    unfold increment
    apply le_trans _ (peak_ge _ p)
    split <;> simp
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  refine Finset.sup'_le univ_nonempty _ ?_
  intro p _
  split
  · apply max_le (by positivity)
    have hp := peak_ge v p
    linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) H),
      le_abs_self (peak v), neg_le_abs x]
  · positivity

#print axioms stable

variable [MeasurableSpace D] {μ : Measure D}

theorem width_limit (read : P → Bool) (v : D → P → ℝ) (x : D → ℝ) (p : D → P)
    (hv : ∀ i, Integrable (fun d => v d i) μ) (hx : Integrable x μ)
    (best : ∀ᵐ d ∂μ, ∀ q, q ≠ p d → v d q < v d (p d))
    (high : ∀ᵐ d ∂μ, x d ≤ v d (p d)) :
    Integrable (fun d => limitCost read (v d) (x d) (p d)) μ ∧
    Tendsto (fun H => ∫ d, increment read (v d) (x d) H ∂μ) atTop
      (𝓝 (∫ d, limitCost read (v d) (x d) (p d) ∂μ)) := by
  let F := fun H d => increment read (v d) (x d) H
  let f := fun d => limitCost read (v d) (x d) (p d)
  let b := fun d => |peak (v d)| + |x d|
  have hp : Integrable (fun d => peak (v d)) μ :=
    integrable_max univ_nonempty (fun i d => v d i) (fun i _ => hv i)
  have hb : Integrable b μ := hp.abs.add hx.abs
  have hF (H : ℕ) : AEStronglyMeasurable (F H) μ := by
    apply Integrable.aestronglyMeasurable
    unfold F increment peak
    refine integrable_max univ_nonempty (fun i d =>
      if read i then max 0 (((H:ℝ)+1)*v d i - (H*peak (v d)+x d)) else 0) ?_
    intro i _
    by_cases hi : read i
    · simp only [if_pos hi]
      exact (integrable_zero _ _ _).sup (((hv i).const_mul _).sub ((hp.const_mul _).add hx))
    · simp [hi]
  have hl : ∀ᵐ d ∂μ, Tendsto (fun H => F H d) atTop (𝓝 (f d)) := by
    filter_upwards [best,high] with d hd hx'
    exact tendsto_const_nhds.congr' ((stable read (v d) (x d) (p d) hd hx').mono (fun _ h => h.symm))
  have bound (H) : ∀ᵐ d ∂μ, ‖F H d‖ ≤ b d :=
    Eventually.of_forall fun d => increment_bound _ _ _ _
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae _ hF hl) ?_,
    tendsto_integral_of_dominated_convergence b hF hb bound hl⟩
  filter_upwards [hl] with d hd
  exact le_of_tendsto hd.norm (Eventually.of_forall fun H => increment_bound _ _ _ _)

#print axioms width_limit

def base (v : P → ℝ) (x : ℝ) (H : ℕ) := peak fun p => H*v p+x

def joined (read : P → Bool) (v : P → ℝ) (x : ℝ) (H : ℕ) :=
  peak fun p => if read p then max (H*v p+x) (((H:ℝ)+1)*v p) else H*v p+x

theorem increment_eq (read : P → Bool) (v : P → ℝ) (x : ℝ) (H : ℕ) :
    increment read v x H = joined read v x H - base v x H := by
  have hb : base v x H = H*peak v+x := by
    refine le_antisymm (sup'_le univ_nonempty _ fun p _ =>
      add_le_add_right (mul_le_mul_of_nonneg_left (peak_ge v p) (Nat.cast_nonneg H)) _) ?_
    obtain ⟨p,_,hp⟩ := exists_mem_eq_sup' univ_nonempty v
    rw [show peak v = v p from hp]
    exact peak_ge (fun q => H*v q+x) p
  have ha : base v x H ≤ joined read v x H := by
    refine sup'_le univ_nonempty _ fun p _ => le_trans ?_ (peak_ge _ p)
    split <;> simp
  apply le_antisymm
  · refine sup'_le univ_nonempty _ fun p _ => ?_
    split
    · next h =>
      refine max_le (sub_nonneg.mpr ha) ?_
      rw [← hb]
      apply sub_le_sub _ le_rfl
      refine le_trans ?_ (peak_ge _ p)
      simp [h]
    · exact sub_nonneg.mpr ha
  · have hn : 0 ≤ increment read v x H := by
      obtain ⟨p⟩ := ‹Nonempty P›
      refine le_trans ?_ (peak_ge _ p)
      split <;> simp
    rw [sub_le_iff_le_add]
    refine sup'_le univ_nonempty _ fun p _ => ?_
    have h1 := (show H*v p+x ≤ base v x H from peak_ge (fun q => H*v q+x) p).trans
      (le_add_of_nonneg_left hn)
    split
    · next h =>
      refine max_le h1 ?_
      rw [← sub_le_iff_le_add, hb]
      refine le_trans ?_ (peak_ge _ p)
      simp [h]
    · exact h1

end ATG.Flux
