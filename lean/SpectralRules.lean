import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Closed constraints on the values of nonzero tensor identifiers.
The caller fixes which restrictions, tensor products, sums and wire
gatherings are available. The topology is that of pointwise convergence. -/
noncomputable section
namespace ATG.Wire

inductive Rule (T : Type)
  | positive (t : T)
  | vanish (t : T)
  | mono (x y : T)
  | product (x y z : T)
  | rank (x scale : T) (bits : ℝ)
  | direct (x y z scale : T)
  | gather (x : T) (weights : List (T × ℝ))

namespace Rule
open Real Filter
open scoped Topology
variable {T : Type}

/-- The direct-sum equation is imposed only at positive scale. At zero
scale, rank bounds together with positivity force the values to vanish. -/
def Holds (r : Rule T) (h : T → ℝ) : Prop :=
  match r with
  | .positive t => 0 ≤ h t
  | .vanish t => h t = 0
  | .mono x y => h x ≤ h y
  | .product x y z => h z = h x + h y
  | .rank x scale bits => h x ≤ h scale * bits
  | .direct x y z scale => 0 < h scale →
      exp (log 2 * h z / h scale) =
      exp (log 2 * h x / h scale) + exp (log 2 * h y / h scale)
  | .gather x weights => h x ≤ (weights.map fun p => p.2 * h p.1).sum

def uses [DecidableEq T] (r : Rule T) : Finset T :=
  match r with
  | .positive t | .vanish t => {t}
  | .mono x y | .rank x y _ => {x,y}
  | .product x y z => {x,y,z}
  | .direct x y z scale => {x,y,z,scale}
  | .gather x weights => insert x (weights.map Prod.fst).toFinset

theorem locality [DecidableEq T] (r : Rule T) {h k : T → ℝ}
    (eq : ∀ t ∈ r.uses, h t = k t) : r.Holds h ↔ r.Holds k := by
  cases r with
  | positive t | vanish t => simp only [Holds, eq t (by simp [uses])]
  | mono x y | rank x y _ =>
    simp only [Holds, eq x (by simp [uses]), eq y (by simp [uses])]
  | product x y z =>
    simp only [Holds, eq x (by simp [uses]), eq y (by simp [uses]), eq z (by simp [uses])]
  | direct x y z s =>
    simp only [Holds, eq x (by simp [uses]), eq y (by simp [uses]), eq z (by simp [uses]),
      eq s (by simp [uses])]
  | gather x w =>
    have e : (w.map fun p => p.2 * h p.1) = (w.map fun p => p.2 * k p.1) := by
      apply List.map_congr_left
      intro p hp
      rw [eq p.1 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem hp)))]
    simp only [Holds, eq x (by simp [uses]), e]

private theorem gather_continuous (w : List (T × ℝ)) :
    Continuous (fun h : T → ℝ => (w.map fun p => p.2 * h p.1).sum) := by
  induction w with
  | nil => exact continuous_const
  | cons p w ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_const.mul (continuous_apply _)).add ih

theorem closed (r : Rule T) : IsClosed {h | r.Holds h} := by
  cases r with
  | positive t => exact isClosed_le continuous_const (continuous_apply t)
  | vanish t => exact isClosed_eq (continuous_apply t) continuous_const
  | mono x y => exact isClosed_le (continuous_apply x) (continuous_apply y)
  | product x y z =>
    exact isClosed_eq (continuous_apply z)
      ((continuous_apply x).add (continuous_apply y))
  | rank x s _ => exact isClosed_le (continuous_apply x) ((continuous_apply s).mul continuous_const)
  | gather x w => exact isClosed_le (continuous_apply x) (gather_continuous w)
  | direct x y z s =>
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro h hh
    change ¬ Holds (.direct x y z s) h at hh
    rw [Holds, Classical.not_imp] at hh
    have pos := hh.1
    have ce (t : T) :
        ContinuousAt (fun f : T → ℝ => exp (log 2 * f t / f s)) h :=
      ((continuousAt_const.mul (continuous_apply t).continuousAt).div
        (continuous_apply s).continuousAt pos.ne').rexp
    filter_upwards [continuousAt_const.eventually_lt (continuous_apply s).continuousAt pos,
      ((ce z).ne_iff_eventually_ne ((ce x).add (ce y))).mp hh.2] with k hk hne
    exact fun valid => hne (valid hk)

#print axioms locality
#print axioms closed
end Rule
end ATG.Wire
