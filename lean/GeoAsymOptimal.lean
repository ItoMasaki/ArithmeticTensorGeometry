import GeoAsymNormalize
import GeoAsymGrid

/-! Exact optimum for arbitrary side capacities and nonnegative diagonal
demands. The minimum on a rational grid bounds it from above and the
mesh gives a uniform error bound independent of the Gram rank. -/
noncomputable section
namespace ATG.Geo
open Finset

def framePrice (d : Fin 4 → ℕ) (k : ℕ) (a b : ℝ) (x : Fin 6 → ℝ) :=
  asymPrice d k a b (frameDistance x)

def asymOpt (d : Fin 4 → ℕ) (k : ℕ) (a b : ℝ) : ℝ :=
  sInf (framePrice d k a b '' {x | FrameValid x})

def asymScale (d : Fin 4 → ℕ) (a b : ℝ) : ℝ :=
  (univ.sup d : ℕ) + a + b

theorem frame_compact : IsCompact {x | FrameValid x} := by
  have eq : {x | FrameValid x} = Metric.closedBall (0 : Fin 6 → ℝ) 1 ∩
      ⋃ i : Fin 6, {x : Fin 6 → ℝ | |x i| = 1} := by
    ext x
    simp only [FrameValid,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iUnion,
      Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one,Real.norm_eq_abs]
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i).abs continuous_const)

theorem frame_nonempty : {x | FrameValid x}.Nonempty :=
  ⟨fun _ => 1,fun _ => by simp,0,by simp⟩

variable (d : Fin 4 → ℕ) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

theorem frame_price_stable {x y : Fin 6 → ℝ} (hx : FrameValid x) (hy : FrameValid y)
    {r : ℝ} (hr : 0 ≤ r) (close : ∀ i, |x i - y i| ≤ r) :
    |framePrice d k a b x - framePrice d k a b y| ≤ 10 * asymScale d a b * r := by
  unfold asymScale
  rw [mul_comm (10:ℝ),mul_assoc]
  exact asym_price_lipschitz d k ha hb (fun i => Nat.cast_le.mpr (le_sup (mem_univ i)))
    (by positivity) (frame_distance_lipschitz hx hy hr close)

theorem asym_minimum :
    ∃ x, FrameValid x ∧ framePrice d k a b x = asymOpt d k a b ∧
      ∀ y, FrameValid y → asymOpt d k a b ≤ framePrice d k a b y := by
  have continuous : ContinuousOn (framePrice d k a b) {x | FrameValid x} := by
    apply LipschitzOnWith.continuousOn (K := ⟨10 * asymScale d a b,
      by unfold asymScale; positivity⟩)
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq]
    exact frame_price_stable d k ha hb hx hy dist_nonneg
      (fun i => by rw [← Real.dist_eq]; exact dist_le_pi_dist x y i)
  obtain ⟨x,hx,h⟩ := frame_compact.exists_isMinOn frame_nonempty continuous
  have eq : framePrice d k a b x = asymOpt d k a b := by
    symm
    apply IsLeast.csInf_eq
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact h hy
  exact ⟨x,hx,eq,fun _ hy => eq.ge.trans (h hy)⟩

theorem asym_bound_iff (m : ℝ) : AsymBound d k a b m ↔ m ≤ asymOpt d k a b := by
  obtain ⟨x,hx,eq,least⟩ := asym_minimum d k ha hb
  rw [asym_frame_iff]
  exact ⟨fun h => (h x hx).trans_eq eq,fun h y hy => h.trans (least y hy)⟩

/-- The same optimal margin is attained by an actual Euclidean cut profile. -/
theorem asym_attained :
    ∃ P : Cuts (Fin 4), GramFull P ∧ 0 < width P.w univ ∧
      P.quoteSupply Clifford.S (asymBits d) k - diagonalCost P a b =
        width P.w univ * asymOpt d k a b := by
  obtain ⟨x,hx,eq,_⟩ := asym_minimum d k ha hb
  obtain ⟨P,full,pos,h⟩ := frame_realization hx
  refine ⟨P,full,pos,?_⟩
  rw [asym_quote P pos,← h,← eq]
  rfl

/-- Any uniform lower estimate on the finite grid transfers to the continuum. -/
theorem asym_grid_lower (n : ℕ) (hn : 0 < n) (m : ℝ)
    (h : ∀ y ∈ frameGrid n, m ≤ framePrice d k a b y) :
    m - 5 * asymScale d a b / n ≤ asymOpt d k a b := by
  obtain ⟨x,hx,eq,_⟩ := asym_minimum d k ha hb
  obtain ⟨y,hy,close⟩ := frame_grid_nearest n hn hx
  have le := (abs_le.mp (frame_price_stable d k ha hb hx (frame_grid_valid hy)
    (by positivity) close)).1
  rw [show 10 * asymScale d a b * (1 / (2 * (n:ℝ))) = 5 * asymScale d a b / n by ring] at le
  linarith only [h y hy,le,eq]

theorem asym_grid_enclosure (n : ℕ) (hn : 0 < n) :
    ∃ y ∈ frameGrid n, (∀ z ∈ frameGrid n, framePrice d k a b y ≤ framePrice d k a b z) ∧
      framePrice d k a b y - 5 * asymScale d a b / n ≤ asymOpt d k a b ∧
      asymOpt d k a b ≤ framePrice d k a b y := by
  obtain ⟨x,hx,_,least⟩ := asym_minimum d k ha hb
  obtain ⟨w,hw,_⟩ := frame_grid_nearest n hn hx
  obtain ⟨y,hy,h⟩ := exists_min_image (frameGrid n) (framePrice d k a b) ⟨w,hw⟩
  exact ⟨y,hy,h,asym_grid_lower d k ha hb n hn _ h,least y (frame_grid_valid hy)⟩

/-- Includes the boundary case of zero optimal slack. -/
theorem asym_grid_iff (m : ℝ) :
    AsymBound d k a b m ↔ ∀ n : ℕ, 0 < n → ∀ y ∈ frameGrid n, m ≤ framePrice d k a b y := by
  constructor
  · intro h n _ y hy
    exact (asym_frame_iff _ _ _ _ _).mp h y (frame_grid_valid hy)
  intro h
  rw [asym_bound_iff d k ha hb]
  apply le_of_not_gt
  intro bad
  have diff := sub_pos.mpr bad
  obtain ⟨n,hn⟩ := exists_nat_gt (5 * asymScale d a b / (m - asymOpt d k a b))
  have pos : 0 < (n:ℝ) := lt_of_le_of_lt (by unfold asymScale; positivity) hn
  have lt := (div_lt_iff₀ pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ diff).mp hn)
  have hn' : 0 < n := by exact_mod_cast pos
  linarith only [lt,asym_grid_lower d k ha hb n hn' m (h n hn')]

#print axioms frame_compact
#print axioms frame_nonempty
#print axioms frame_price_stable
#print axioms asym_minimum
#print axioms asym_bound_iff
#print axioms asym_attained
#print axioms asym_grid_lower
#print axioms asym_grid_enclosure
#print axioms asym_grid_iff
end ATG.Geo
