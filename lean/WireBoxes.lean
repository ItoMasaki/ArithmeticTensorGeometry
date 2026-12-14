import FluxAssembly
import WireOptimum
import Mathlib.Tactic.FinCases

/-! Apply one common probe to Z, L, G and the selector J.
Each tile contains one copy for the summand and two for the selector.
Images may differ at every center and every scale. -/
noncomputable section
namespace ATG.Wire.System
open Filter Finset ATG.Modular ATG.Flux ATG.ErrorSpectrum

variable {E T : Type} [PseudoMetricSpace E] [DecidableEq E] [DecidableEq T]
  (S : System E T)

def ceilings (w P KL KG Δ : ℝ) : Fin 4 → ℝ :=
  ![P, w + KL, w + KG, Δ]

/-- Cost before removing the auxiliary wires or bounding any of the four values. -/
def raw (t : Fin 4 → T) (c : Counts) (h : T → ℝ) (probe : ℝ) : ℝ :=
  c.z*h (t 0) + c.l*h (t 1) + c.g*h (t 2) + ATG.Modular.bits c*h (t 3)
    + ((c.z : ℝ)+c.l+c.g)*(probe+2*probe)

omit [DecidableEq T] in
private theorem per_center (c : Counts) (t : Fin 4 → T) (h : T → ℝ)
    {w P KL KG Δ s D d : ℝ} (le : d ≤ D)
    (upper : ∀ i, h (t i) + d ≤ ceilings w P KL KG Δ i + s + D) :
    raw t c h d ≤ ((c.z : ℝ)+c.l+c.g)*(w+D+2*D) + c.z*(-(w-P)+s) +
      c.l*(KL+s) + c.g*(KG+s) + ATG.Modular.bits c*(Δ+s) := by
  have hz : h (t 0) + d ≤ P+s+D := upper 0
  have hl : h (t 1) + d ≤ w+KL+s+D := upper 1
  have hg : h (t 2) + d ≤ w+KG+s+D := upper 2
  have hj : h (t 3) + d ≤ Δ+s+D := upper 3
  have sel : 0 ≤ ATG.Modular.bits c ∧
      ATG.Modular.bits c ≤ 2*((c.z : ℝ)+c.l+c.g) := by
    simpa [Profile.cost, Profile.volume, Profile.Z, Profile.L, Profile.G] using
      selector ⟨1,fun _ => c⟩
  have unused := mul_nonneg (sub_nonneg.mpr sel.2) (sub_nonneg.mpr le)
  unfold raw
  linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg c.z),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg c.l),
    mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg c.g),
    mul_le_mul_of_nonneg_left hj sel.1,unused]

/-- Geometric input. For each large box its retained cost is bounded using
the actual image evaluations, including all three probe copies per tile. -/
def ImageUpper (t : Fin 4 → T) (V : Finset E) (m : ℕ) (a b s w : ℝ)
    (M : ℕ → ℝ) (scale : ℕ → ℕ) (tile : ℝ) : Prop :=
  tile = w + m * cost V + 2*(m * cost V) ∧
  ∀ᶠ N : ℕ in atTop, ∃ (p : Profile) (h : Fin p.n → T → ℝ),
    (∀ i, S.Image V (h i)) ∧ 0 < p.volume ∧ p.L ≤ a*p.volume ∧ p.G ≤ b*p.volume ∧
    M N ≤ scale N * (s/3 +
      (∑ i, raw t (p.count i) (h i) (m * imageCost S.wire V (h i))) / p.volume)

omit [DecidableEq E] in
theorem sum_images (t : Fin 4 → T) (V : Finset E) (m : ℕ) {a b s w P KL KG Δ : ℝ}
    (bound : ∀ h, S.Image V h → ∀ i,
      h (t i) + m * imageCost S.wire V h ≤ ceilings w P KL KG Δ i + s + m * cost V)
    (M : ℕ → ℝ) (scale : ℕ → ℕ) (tile : ℝ)
    (estimate : S.ImageUpper t V m a b s w M scale tile) :
    Upper a b s (w-P) KL KG Δ M scale tile := by
  obtain ⟨tile_eq,estimate⟩ := estimate
  filter_upwards [estimate] with N hn
  obtain ⟨p,h,im,hv,hL,hG,hc⟩ := hn
  refine ⟨p,-(w-P)+s,KL+s,KG+s,Δ+s,0,0,hv,hL,hG,le_rfl,le_rfl,
    by simp,by simp,by simp,by simp,hc.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have one (i : Fin p.n) :
      m * imageCost S.wire V (h i) ≤ m * cost V := by
    have hn := loss_nonneg _ _ _ ((S.tests_iff _ _).mp (im i).tests).2
    rw [loss_eq] at hn
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hn) (Nat.cast_nonneg m)
  have sum := sum_le_sum (s := univ) (fun i _ =>
    per_center (p.count i) t (h i) (one i) (bound (h i) (im i)))
  rw [← tile_eq] at sum
  simp only [sum_add_distrib, ← sum_mul] at sum
  rw [show tile + s/3 = s/3 + tile by ring, add_assoc]
  apply add_le_add_left
  rw [← mul_div_cancel_right₀ tile hv.ne', ← add_div]
  apply div_le_div_of_nonneg_right _ hv.le
  simp only [Profile.volume, Profile.Z, Profile.L, Profile.G, Profile.cost, mul_zero,
    add_zero, zero_mul, sub_zero]
  linarith only [sum]


/-- The box hypothesis here supplies actual image costs. The four separate
probe comparisons in Boxes.upper are consequences of flat bounds. -/
theorem modular_from_images {e KL KG Δ w P : ℝ} {b q : ℕ} (he : 0 ≤ e)
    (ht : 0 < theta e b q) (hl : 0 ≤ KL) (hg : 0 ≤ KG) (hd : 0 ≤ Δ)
    (t : Fin 4 → T) (o : E) (seed : Finset E)
    (flat : ∀ i h, S.Flat h → h (t i) ≤ ceilings w P KL KG Δ i)
    (assemble : ∀ a u s : ℝ, alpha e < a → beta b q < u → a+u < 1 → 0 < s →
      ∀ V, seed ⊆ V → o ∈ V → (∀ i, S.sites (t i) ⊆ V) → ∀ m : ℕ,
        Nonempty (BoxesWith s (S.ImageUpper t V m a u s w))) :
    theta e b q * (w-P) ≤ alpha e*KL + beta b q*KG +
      Δ*entropy (theta e b q) (alpha e) (beta b q) := by
  apply modular_from_boxes he ht hl hg hd
  intro a u s ha hu hau hs
  obtain ⟨V,sub,ho,cov,m,bound⟩ :=
    S.simultaneous t o seed (ceilings w P KL KG Δ) hs flat
  obtain ⟨B⟩ := assemble a u s ha hu hau hs V sub ho cov m
  exact ⟨B.mapUpper (S.sum_images t V m bound)⟩

#print axioms sum_images
#print axioms modular_from_images
end ATG.Wire.System

namespace ATG.Wire.Atlas
open ATG.Flux ATG.ErrorSpectrum ATG.Modular

variable {E T : Type} [PseudoMetricSpace E] [DecidableEq T]
  {S : System E T} (A : Atlas S)

def excess (w : ℝ) (t : T) := max 0 (A.optimum t - w)

/-- A loop can serve as a zero-cost placeholder in a profile with
zero occurrences of an omitted summand. -/
theorem loop (g : A.Gathering) (ex : ∃ h, A.Flat h) (o : E) {w : ℝ} (hw : 0 ≤ w) :
    A.optimum (S.wire o o) = 0 ∧ A.excess w (S.wire o o) = 0 := by
  obtain ⟨h,ok,eq,_⟩ := A.attained o g ex (S.wire o o)
  have hv := eq.symm.trans ((ok.2.2 o o).trans (dist_self o))
  exact ⟨hv, by simp [excess,hv,hw]⟩

/-- Substitute the actual flat optima of Z, L and G, in that order.
The fourth coordinate is the selector, whose flat bound is Δ. -/
theorem modular_from_optima [DecidableEq E] {e Δ w : ℝ} {b q : ℕ} (he : 0 ≤ e)
    (ht : 0 < theta e b q) (g : A.Gathering) (ex : ∃ h, A.Flat h)
    (t : Fin 4 → T) (o : E) (seed : Finset E) (selector : A.optimum (t 3) ≤ Δ)
    (assemble : ∀ a u s : ℝ, alpha e < a → beta b q < u → a+u < 1 → 0 < s →
      ∀ V, seed ⊆ V → o ∈ V → (∀ i, S.sites (t i) ⊆ V) → ∀ m : ℕ,
        Nonempty (BoxesWith s (S.ImageUpper t V m a u s w))) :
    theta e b q * (w-A.optimum (t 0)) ≤ alpha e*A.excess w (t 1) +
      beta b q*A.excess w (t 2) + Δ*entropy (theta e b q) (alpha e) (beta b q) := by
  have bound (i : Fin 4) (h : T → ℝ) (ok : S.Flat h) : h (t i) ≤ A.optimum (t i) := by
    obtain ⟨k,_,eq,top⟩ := A.attained o g ex (t i)
    exact (top h ((A.flat_iff h).mpr ok)).trans_eq eq
  have hd : 0 ≤ Δ := by
    obtain ⟨h,ok⟩ := ex
    exact (g.nonnegative h ok _).trans ((bound 3 h ((A.flat_iff h).mp ok)).trans selector)
  have correction (z : T) : A.optimum z ≤ w + A.excess w z :=
    sub_le_iff_le_add'.mp (le_max_right _ _)
  refine S.modular_from_images he ht (le_max_left _ _) (le_max_left _ _) hd t o seed ?_ assemble
  intro i h ok
  apply (bound i h ok).trans
  fin_cases i
  · exact le_rfl
  · exact correction _
  · exact correction _
  · exact selector

#print axioms loop
#print axioms modular_from_optima
end ATG.Wire.Atlas
