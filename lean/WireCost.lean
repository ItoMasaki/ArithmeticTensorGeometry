import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite binary wire probes. Oriented pairs give two copies for each
unordered pair. For genuine wire evaluations the diagonal terms vanish. -/
noncomputable section
namespace ATG.Wire
open Finset

variable {E T : Type} [PseudoMetricSpace E] (wire : E → E → T)

def cost (U : Finset E) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ U, dist x y

def imageCost (U : Finset E) (h : T → ℝ) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ U, h (wire x y)

def loss (U : Finset E) (h : T → ℝ) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ U, (dist x y - h (wire x y))

theorem loss_eq (U : Finset E) (h : T → ℝ) :
    loss wire U h = cost U - imageCost wire U h := by
  simp only [loss, cost, imageCost, sum_sub_distrib]

theorem loss_mul (U : Finset E) (h : T → ℝ) (n : ℕ) :
    n * loss wire U h = n * cost U - n * imageCost wire U h := by
  rw [loss_eq, mul_sub]

theorem loss_continuous (U : Finset E) : Continuous (loss wire U) := by
  unfold loss
  exact continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    continuous_const.sub (continuous_apply _)

theorem loss_nonneg (U : Finset E) (h : T → ℝ)
    (short : ∀ x ∈ U, ∀ y ∈ U, h (wire x y) ≤ dist x y) :
    0 ≤ loss wire U h :=
  sum_nonneg fun x hx => sum_nonneg fun y hy => sub_nonneg.mpr (short x hx y hy)

theorem loss_mono {U V : Finset E} (sub : U ⊆ V) (h : T → ℝ)
    (short : ∀ x ∈ V, ∀ y ∈ V, h (wire x y) ≤ dist x y) :
    loss wire U h ≤ loss wire V h := by
  have hn (x) (hx : x ∈ V) (y) (hy : y ∈ V) : 0 ≤ dist x y - h (wire x y) :=
    sub_nonneg.mpr (short x hx y hy)
  calc
    _ ≤ ∑ x ∈ U, ∑ y ∈ V, (dist x y - h (wire x y)) :=
      sum_le_sum fun x hx => sum_le_sum_of_subset_of_nonneg sub
        fun y hy _ => hn x (sub hx) y hy
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun x hx _ => sum_nonneg (hn x hx)

theorem pair_loss_le (U : Finset E) (h : T → ℝ)
    (short : ∀ x ∈ U, ∀ y ∈ U, h (wire x y) ≤ dist x y)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    dist x y - h (wire x y) ≤ loss wire U h := by
  exact (single_le_sum (f := fun z => dist x z - h (wire x z))
    (fun z hz => sub_nonneg.mpr (short x hx z hz)) hy).trans
    (single_le_sum (f := fun z => ∑ w ∈ U, (dist z w - h (wire z w)))
      (fun z hz => sum_nonneg fun w hw => sub_nonneg.mpr (short z hz w hw)) hx)

/-- A violation of the n-copy test under a uniform gathering bound
forces every probed distance deficit to be strictly below (C-b')/n. -/
theorem near_isometry (U : Finset E) (h : T → ℝ)
    (short : ∀ x ∈ U, ∀ y ∈ U, h (wire x y) ≤ dist x y)
    {value C b' : ℝ} (gather : value ≤ C)
    {n : ℕ} (hn : 0 < n)
    (violation : b' + n * cost U < value + n * imageCost wire U h)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    dist x y - h (wire x y) < (C - b') / n := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ pos, mul_comm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pair_loss_le wire U h short hx hy) pos.le)
  rw [loss_mul]
  linarith only [gather, violation]

theorem exact_of_loss_zero (h : T → ℝ) (short : ∀ x y, h (wire x y) ≤ dist x y)
    (zero : ∀ U, loss wire U h = 0) (x y : E) : h (wire x y) = dist x y := by
  classical
  refine le_antisymm (short x y) (sub_nonpos.mp ?_)
  exact (pair_loss_le wire {x,y} h (fun a _ b _ => short a b)
    (by simp : x ∈ ({x,y} : Finset E)) (by simp : y ∈ ({x,y} : Finset E))).trans_eq
    (zero {x,y})

variable [DecidableEq E]

theorem cost_distinct (U : Finset E) : cost U = ∑ x ∈ U, ∑ y ∈ U.erase x, dist x y := by
  exact sum_congr rfl fun x hx => by simpa using (sum_erase_add _ (dist x) hx).symm

omit [PseudoMetricSpace E] in
theorem imageCost_distinct (U : Finset E) (h : T → ℝ)
    (diag : ∀ x ∈ U, h (wire x x) = 0) :
    imageCost wire U h = ∑ x ∈ U, ∑ y ∈ U.erase x, h (wire x y) := by
  exact sum_congr rfl fun x hx => by
    simpa [diag x hx] using (sum_erase_add _ (fun y => h (wire x y)) hx).symm

#print axioms loss_continuous
#print axioms loss_mono
#print axioms near_isometry
#print axioms exact_of_loss_zero
#print axioms imageCost_distinct
end ATG.Wire
