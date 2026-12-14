import BoundaryFlux
import Probes

/-! Joining the boundary estimate to the finite comparison in v0.6.1.
The endpoint, copying and diagonal bounds remain explicit inputs. -/
noncomputable section
namespace ATG.Flux.Geometry
open Finset MeasureTheory Filter Asymptotics ATG.Boundary ATG.Boundary.Lattice

variable {D P J : Type} [MeasurableSpace D] {μ : Measure D} [Fintype P] [Nonempty P]
  (G : Geometry μ P J)

theorem copy_width (j : J) (H : ℕ) :
    G.copyCost j H =
      (∫ d, joined (G.reads j) (G.pole d) (G.terminal j d) H ∂μ) -
      ∫ d, base (G.pole d) (G.terminal j d) H ∂μ := by
  have hb (i : P) := ((G.hv i).const_mul (H:ℝ)).add (G.hx j)
  have h₀ : Integrable (fun d => base (G.pole d) (G.terminal j d) H) μ :=
    integrable_max univ_nonempty (fun i d => H*G.pole d i + G.terminal j d) (fun i _ => hb i)
  have h₁ : Integrable (fun d => joined (G.reads j) (G.pole d) (G.terminal j d) H) μ := by
    refine integrable_max univ_nonempty (fun i d => if G.reads j i then
      max (H*G.pole d i + G.terminal j d) (((H:ℝ)+1)*G.pole d i)
      else H*G.pole d i + G.terminal j d) ?_
    intro i _
    by_cases hi : G.reads j i
    · simp only [if_pos hi]
      exact (hb i).sup ((G.hv i).const_mul _)
    · simp only [if_neg hi]
      exact hb i
  rw [← integral_sub h₁ h₀]
  simp only [copyCost, increment_eq]

variable [Fintype J] [DecidableEq J]

/-- price H N s is the adjusted cost after copying precisely the groups in s.
At each fixed H all slacks must be achievable as N increases. -/
structure Assembly (scale : ℕ → ℕ) (r : ℕ → J → ℝ) (a M : ℕ → ℝ) where
  price : ℕ → ℕ → Finset J → ℝ
  interpolate : ∀ H : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    price H N ∅ ≤ (2*H*G.width*a N + 2*M N)/2 + ε*scale N
  extend : ∀ H : ℕ, ∀ ε : ℝ, 0 < ε → ∀ s : Finset J, ∀ j ∉ s, ∀ᶠ N : ℕ in atTop,
    price H N (insert j s) ≤ price H N s + r N j *
      ((∫ d, joined (G.reads j) (G.pole d) (G.terminal j d) H ∂μ) -
       ∫ d, base (G.pole d) (G.terminal j d) H ∂μ) + ε*scale N
  outer : ∀ H : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ((H:ℝ)+1)*G.width*a N ≤ price H N univ + ε*scale N

variable {scale : ℕ → ℕ} {r : ℕ → J → ℝ} {a M : ℕ → ℝ}

theorem copy_all (A : G.Assembly scale r a M) (H : ℕ) {η : ℝ} (hη : 0 < η) (s : Finset J) :
    ∀ᶠ N : ℕ in atTop, A.price H N s ≤
      A.price H N ∅ + ∑ j ∈ s, r N j * G.copyCost j H + η*scale N := by
  induction s using Finset.induction_on generalizing η with
  | empty =>
      exact Eventually.of_forall fun N => by
        rw [sum_empty, add_zero]
        exact le_add_of_nonneg_right (by positivity)
  | @insert j s hj ih =>
      have hh := half_pos hη
      filter_upwards [ih hh, A.extend H _ hh s j hj] with N h₀ h₁
      rw [sum_insert hj, G.copy_width j H]
      linarith only [h₀,h₁]

def prepare (A : G.Assembly scale r a M) : G.Preparation scale r a M where
  replica H N c := c = A.price H N ∅
  diagonal H N c := c = A.price H N univ
  midpoint H η he := by
    filter_upwards [A.interpolate H η he] with N h
    exact ⟨_,rfl,by linarith⟩
  copy H η he := by
    filter_upwards [G.copy_all A H he univ] with N h c hc
    subst c
    exact ⟨_,rfl,h⟩
  converse H η he := by
    filter_upwards [A.outer H η he] with N h u hu
    subst u
    exact h

#print axioms prepare
end ATG.Flux.Geometry

namespace ATG.Flux
open Filter Asymptotics MeasureTheory ATG.Modular ATG.Boundary ATG.ErrorSpectrum

def Upper (a b s d KL KG Δ : ℝ) (M : ℕ → ℝ) (scale : ℕ → ℕ) (tile : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ (p : Profile) (z l g j x y : ℝ),
    0 < p.volume ∧ p.L ≤ a*p.volume ∧ p.G ≤ b*p.volume ∧
    0 ≤ x ∧ 0 ≤ y ∧ z-x ≤ -d+s ∧ l-x ≤ KL+s ∧ g-x ≤ KG+s ∧ j-y ≤ Δ+s ∧
    M N ≤ scale N * (tile + s/3 +
      (p.Z*z + p.L*l + p.G*g + p.cost*j - (x+2*y)*p.volume)/p.volume)

/-- Data for one pair of cutoffs and one mesh accuracy. All geometry
may depend on those choices. The scale N is allowed to grow afterwards. -/
structure BoxesWith (s : ℝ) (test : (ℕ → ℝ) → (ℕ → ℕ) → ℝ → Prop) where
  D : Type
  [md : MeasurableSpace D]
  μ : Measure D
  J : Type
  P : Type
  [fj : Fintype J]
  [dj : DecidableEq J]
  [fp : Fintype P]
  [np : Nonempty P]
  G : Geometry μ P J
  A : ℕ → J → Type
  [fa : ∀ N j, Fintype (A N j)]
  [na : ∀ N j, Nonempty (A N j)]
  S : ℕ → Type
  [fs : ∀ N, Fintype (S N)]
  proj : ∀ N p, S N ≃ Incoming (A N) G.reads p
  M : ℕ → ℝ
  scale : ℕ → ℕ
  growing : Tendsto scale atTop atTop
  growth : (fun N => ∑ j, bits (A N j)) =O[atTop] (fun N : ℕ => (scale N:ℝ))
  assembly : G.Assembly scale (fun N j => bits (A N j)) (fun N => bits (S N)) M
  tile : ℝ
  mesh : ∀ᶠ N : ℕ in atTop, scale N*(tile-s/3) ≤ G.flux (fun j => bits (A N j))
  upper : test M scale tile

abbrev Boxes (a b s d KL KG Δ : ℝ) := BoxesWith s (Upper a b s d KL KG Δ)

/-- Keep the geometry, assembly and mesh, and derive the required cost bound. -/
def BoxesWith.mapUpper {s : ℝ} {f g : (ℕ → ℝ) → (ℕ → ℕ) → ℝ → Prop}
    (B : BoxesWith s f) (step : ∀ M scale tile, f M scale tile → g M scale tile) :
    BoxesWith s g :=
  { B with upper := step _ _ _ B.upper }

theorem probe_of_boxes {α β d KL KG Δ : ℝ}
    (h : ∀ a b s : ℝ, α < a → β < b → a+b < 1 → 0 < s →
      Nonempty (Boxes a b s d KL KG Δ)) :
    ProbeComparison α β d KL KG Δ := by
  intro a b s ha hb hab hs
  obtain ⟨B⟩ := h a b s ha hb hab hs
  letI := B.md
  letI := B.fj
  letI := B.dj
  letI := B.fp
  letI := B.np
  letI := B.fa
  letI := B.na
  letI := B.fs
  have result := B.G.boundary_flux_of_projection B.A B.S B.proj B.M B.growth
    (B.G.prepare B.assembly)
  obtain ⟨N,hN,hmesh,hupper,hgap⟩ := ((B.growing.eventually (eventually_gt_atTop (0:ℕ))).and
    (B.mesh.and (B.upper.and (result.bound (show 0 < s/3 by positivity))))).exists
  obtain ⟨p,z,l,g,j,x,y,hv,hL,hG,hx,hy,hz,hl,hg,hj,hc⟩ := hupper
  refine ⟨p,z,l,g,j,x,y,hv,hL,hG,hx,hy,hz,hl,hg,hj,?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)] at hgap
  have low := (le_max_right _ _).trans hgap
  let u := p.Z*z + p.L*l + p.G*g + p.cost*j - (x+2*y)*p.volume
  have hu : -s ≤ u/p.volume := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < B.scale N by positivity)
    unfold u
    linarith only [low,hmesh,hc]
  have hh := (le_div_iff₀ hv).mp hu
  unfold u at hh
  linarith only [hh]

theorem modular_from_boxes {e KL KG Δ w P : ℝ} {b q : ℕ} (he : 0 ≤ e)
    (ht : 0 < theta e b q) (hl : 0 ≤ KL) (hg : 0 ≤ KG) (hd : 0 ≤ Δ)
    (h : ∀ a u s : ℝ, alpha e < a → beta b q < u → a+u < 1 → 0 < s →
      Nonempty (Boxes a u s (w-P) KL KG Δ)) :
    theta e b q * (w-P) ≤ alpha e*KL + beta b q*KG +
      Δ*entropy (theta e b q) (alpha e) (beta b q) :=
  modular_from_probes he ht hl hg hd (probe_of_boxes h)

#print axioms modular_from_boxes
end ATG.Flux
