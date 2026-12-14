import SpectralRules
import WireCompact
import WireCost

/-! Testing flat bounds by finitely many binary wires.
We use the compact product over all nonzero placed tensors at once.
There is no countability or common target-space requirement. -/
noncomputable section
namespace ATG.Wire
open Finset

/-- A tensor identifier includes its placement. The rule set records
the tensor operations, restrictions and compatibility of placements.
load is the number of input bits gathered from a particular site. -/
structure System (E T : Type) where
  sites : T → Finset E
  wire : E → E → T
  ends : ∀ x y z, z ∈ sites (wire x y) → z = x ∨ z = y
  load : T → E → ℝ
  nonneg : ∀ t x, 0 ≤ load t x
  rules : Set (Rule T)

namespace System
variable {E T : Type} [PseudoMetricSpace E] [DecidableEq E] [DecidableEq T]
  (S : System E T)

def localTests (U : Finset E) : Set (T → ℝ) :=
  (⋂ r ∈ S.rules, ⋂ (_ : ∀ t ∈ r.uses, S.sites t ⊆ U), {h | r.Holds h}) ∩
  (⋂ x ∈ U, ⋂ y ∈ U, {h | h (S.wire x y) ≤ dist x y})

omit [DecidableEq E] in
theorem tests_iff (U : Finset E) (h : T → ℝ) :
    h ∈ S.localTests U ↔
    (∀ r ∈ S.rules, (∀ t ∈ r.uses, S.sites t ⊆ U) → r.Holds h) ∧
      (∀ x ∈ U, ∀ y ∈ U, h (S.wire x y) ≤ dist x y) := by
  simp only [localTests, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]

omit [DecidableEq E] in
theorem tests_closed (U : Finset E) : IsClosed (S.localTests U) := by
  apply IsClosed.inter
  · exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      r.closed
  · exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply _) continuous_const

omit [DecidableEq E] in
theorem tests_mono (U V : Finset E) (sub : U ⊆ V) : S.localTests V ⊆ S.localTests U := by
  intro h hv
  obtain ⟨laws,short⟩ := (S.tests_iff V h).mp hv
  exact (S.tests_iff U h).mpr ⟨fun r hr ok => laws r hr (fun t ht =>
    (ok t ht).trans sub), fun x hx y hy => short x (sub hx) y (sub hy)⟩

/-- A whole flat in the supplied rule system. -/
def Flat (h : T → ℝ) :=
  (∀ r ∈ S.rules, r.Holds h) ∧ ∀ x y, h (S.wire x y) = dist x y

theorem recover {h : T → ℝ} (ok : ∀ U, h ∈ S.localTests U)
    (zero : ∀ U, loss S.wire U h = 0) : S.Flat h := by
  constructor
  · intro r hr
    let U := r.uses.biUnion S.sites
    apply ((S.tests_iff U h).mp (ok U)).1 r hr
    exact fun t ht z hz => mem_biUnion.mpr ⟨t,ht,hz⟩
  · apply exact_of_loss_zero S.wire h _ zero
    intro x y
    exact ((S.tests_iff {x,y} h).mp (ok _)).2 x (by simp) y (by simp)

/-- Values outside U are irrelevant. The uniform bound on each
coordinate comes from gathering its legs at o. -/
structure Image (U : Finset E) (h : T → ℝ) : Prop where
  tests : h ∈ S.localTests U
  nonnegative : ∀ t, S.sites t ⊆ U → 0 ≤ h t
  gather : ∀ o ∈ U, ∀ t, S.sites t ⊆ U →
    h t ≤ ∑ x ∈ S.sites t, S.load t x * h (S.wire x o)

def budget (o : E) (t : T) := ∑ x ∈ S.sites t, S.load t x * dist x o

def box (o : E) : Set (T → ℝ) := {h | ∀ t, h t ∈ Set.Icc 0 (S.budget o t)}

omit [DecidableEq E] [DecidableEq T] in
theorem compact_box (o : E) : IsCompact (S.box o) :=
  isCompact_pi_infinite (s := fun t => Set.Icc 0 (S.budget o t)) fun _ => isCompact_Icc

theorem pack {U : Finset E} {h : T → ℝ} (im : S.Image U h) {o : E} (ho : o ∈ U) :
    ∃ k ∈ S.box o, k ∈ S.localTests U ∧ ∀ t, S.sites t ⊆ U → h t = k t := by
  let k := fun t => if S.sites t ⊆ U then h t else 0
  have eq (t) (ht : S.sites t ⊆ U) : h t = k t := (if_pos ht).symm
  obtain ⟨laws,short⟩ := (S.tests_iff U h).mp im.tests
  refine ⟨k, ?_, (S.tests_iff U k).mpr ⟨?_,?_⟩, eq⟩
  · intro t
    by_cases ht : S.sites t ⊆ U
    · rw [← eq t ht]
      exact ⟨im.nonnegative t ht, (im.gather o ho t ht).trans
        (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
          (short x (ht hx) o ho) (S.nonneg _ _))⟩
    · simp only [k, if_neg ht, Set.mem_Icc, le_refl, true_and]
      exact sum_nonneg fun x _ => mul_nonneg (S.nonneg _ _) dist_nonneg
  · exact fun r hr cov => (r.locality (fun t ht => eq t (cov t ht))).mp (laws r hr cov)
  · intro x hx y hy
    have cov : S.sites (S.wire x y) ⊆ U := by
      intro z hz
      rcases S.ends x y z hz with rfl | rfl <;> assumption
    rw [← eq _ cov]
    exact short x hx y hy

#print axioms recover

/-- The compactness argument produces actual sites and an integer multiplicity.
It uses strict slack, even if the flat optimum is attained. -/
theorem transfer (t : T) (o : E) (seed : Finset E) {b b' : ℝ} (gap : b < b')
    (flat : ∀ h, S.Flat h → h t ≤ b) :
    ∃ U, seed ⊆ U ∧ o ∈ U ∧ S.sites t ⊆ U ∧
      ∃ n : ℕ, ∀ h, S.Image U h → h t ≤ b' + n * loss S.wire U h := by
  obtain ⟨U,sub,n,bound⟩ := finite_penalty (S.compact_box o) S.localTests S.tests_closed S.tests_mono
    (loss S.wire) (loss_continuous S.wire)
    (fun U h _ ok => loss_nonneg _ _ _ ((S.tests_iff U h).mp ok).2)
    (fun U V inc h _ ok => loss_mono _ inc _ ((S.tests_iff V h).mp ok).2)
    (fun h => h t) (continuous_apply _) gap
    (fun h _ ok hz => flat h (S.recover ok hz)) (insert o (seed ∪ S.sites t))
  have ho := sub (mem_insert_self _ _)
  have ht : S.sites t ⊆ U := fun x hx => sub (mem_insert_of_mem (mem_union_right _ hx))
  refine ⟨U,fun x hx => sub (mem_insert_of_mem (mem_union_left _ hx)),ho,ht,n,?_⟩
  intro h im
  obtain ⟨k,hk,ok,eq⟩ := S.pack im ho
  have hloss : loss S.wire U h = loss S.wire U k := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [eq (S.wire x y) (by
      intro z hz
      rcases S.ends x y z hz with rfl | rfl <;> assumption)]
  rw [eq t ht,hloss]
  exact bound k hk ok

omit [DecidableEq E] in
theorem restrict {U V : Finset E} (sub : U ⊆ V) {h : T → ℝ} (im : S.Image V h) :
    S.Image U h :=
  ⟨S.tests_mono _ _ sub im.tests, fun t ht => im.nonnegative t (Subset.trans ht sub),
   fun o ho t ht => im.gather o (sub ho) t (Subset.trans ht sub)⟩

/-- One and the same product of wires works for a finite family. -/
theorem simultaneous {I : Type} [Fintype I] (t : I → T) (o : E) (seed : Finset E)
    (b : I → ℝ) {ε : ℝ} (he : 0 < ε)
    (flat : ∀ i h, S.Flat h → h (t i) ≤ b i) :
    ∃ V, seed ⊆ V ∧ o ∈ V ∧ (∀ i, S.sites (t i) ⊆ V) ∧
      ∃ m : ℕ, ∀ h, S.Image V h → ∀ i,
        h (t i) + m * imageCost S.wire V h ≤ b i + ε + m * cost V := by
  choose U hU using fun i => S.transfer (t i) o seed (lt_add_of_pos_right (b i) he) (flat i)
  choose n hn using fun i => (hU i).2.2.2
  let V := insert o (seed ∪ univ.biUnion U)
  have sub (i : I) : U i ⊆ V := fun x hx => mem_insert_of_mem
    (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ i,hx⟩))
  let m := univ.sup n
  refine ⟨V,fun x hx => mem_insert_of_mem (mem_union_left _ hx),mem_insert_self _ _,
    fun i => Subset.trans (hU i).2.2.1 (sub i),m,?_⟩
  intro h im i
  have short := ((S.tests_iff V h).mp im.tests).2
  have small := S.restrict (sub i) im
  have inc : (n i : ℝ) ≤ m := Nat.cast_le.mpr (le_sup (f := n) (mem_univ i))
  have cmp := mul_le_mul inc (loss_mono S.wire (sub i) h short)
    (loss_nonneg _ _ _ ((S.tests_iff _ _).mp small.tests).2) (Nat.cast_nonneg m)
  rw [loss_mul S.wire V] at cmp
  linarith only [hn i h small,cmp]

#print axioms transfer
#print axioms simultaneous

end ATG.Wire.System
