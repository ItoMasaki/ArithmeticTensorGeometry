import ModularLine
import ModularPointCut

/-! A subdivision property suffices for simultaneous realization of all
wire lengths and diagonal prices on any finite subset of a unit segment.
Subdivision itself is an explicit geometric hypothesis. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open Finset

/-- Insert a prescribed fractional point of a positive wire without
changing any old wire lengths. -/
def CanSubdivide : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] (P : ModularPoint ι)
    (a b : ι), 0 < P.wire a b → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      ∃ Q : ModularPoint (Option ι),
        (∀ i j, Q.wire (some i) (some j) = P.wire i j) ∧
        Q.wire (some a) none = ρ * P.wire a b ∧
        Q.wire none (some b) = (1-ρ) * P.wire a b

private def Fits (s : Finset ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nontrivial ι)
    (P : ModularPoint ι) (f : ℝ → ι),
    ∀ x ∈ s, ∀ y ∈ s, P.wire (f x) (f y) = |x-y|

/-- The labels of t lie to the left of b or at the right endpoint.
After subdivision, the two triangle inequalities through b and 1
force the new wire to every old label. -/
private theorem fits_insert (h : CanSubdivide) {t : Finset ℝ} (old : Fits t)
    {a b : ℝ} (hb : b ∈ t) (one : 1 ∈ t) (ba : b < a) (a1 : a < 1)
    (side : ∀ x ∈ t, x = 1 ∨ x ≤ b) : Fits (insert a t) := by
  obtain ⟨ι,_,_,_,P,f,dist⟩ := old
  have len : P.wire (f b) (f 1) = 1 - b := by
    rw [dist b hb 1 one,abs_sub_comm,abs_of_pos (sub_pos.mpr (ba.trans a1))]
  have pos := sub_pos.mpr (ba.trans a1)
  obtain ⟨Q,keep,left,right⟩ := h ι P (f b) (f 1) (pos.trans_eq len.symm)
    ((a-b)/(1-b)) (div_nonneg (sub_nonneg.mpr ba.le) pos.le)
    ((div_le_one pos).mpr (sub_le_sub_right a1.le _))
  rw [len,div_mul_cancel₀ _ pos.ne'] at left
  rw [len,sub_mul,one_mul,div_mul_cancel₀ _ pos.ne'] at right
  have forced (x : ℝ) (hx : x ∈ t) : Q.wire none (some (f x)) = |a-x| := by
    rcases side x hx with rfl | xb
    · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr a1)]
      linarith only [right]
    have up := Q.wire_triangle none (some (f b)) (some (f x))
    have lo := Q.wire_triangle (some (f 1)) none (some (f x))
    rw [Q.wire_comm none (some (f b)),left,keep,dist b hb x hx,abs_of_nonneg (sub_nonneg.mpr xb)] at up
    rw [keep,dist 1 one x hx,abs_of_pos (sub_pos.mpr (xb.trans_lt (ba.trans a1))),
      Q.wire_comm _ none] at lo
    rw [abs_of_pos (sub_pos.mpr (xb.trans_lt ba))]
    linarith only [up,lo,right]
  have ne (x : ℝ) (hx : x ∈ t) : x ≠ a := by
    rcases side x hx with rfl | xb
    · exact a1.ne'
    exact (xb.trans_lt ba).ne
  let g (x : ℝ) := if x = a then none else some (f x)
  have here : g a = none := if_pos rfl
  have rest (x : ℝ) (hx : x ∈ t) : g x = some (f x) := if_neg (ne x hx)
  refine ⟨Option ι,inferInstance,inferInstance,inferInstance,Q,g,?_⟩
  intro x hx y hy
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
  · simp
  · rw [here,rest y hy',forced y hy']
  · rw [here,rest x hx',Q.wire_comm,abs_sub_comm,forced x hx']
  · rw [rest x hx',rest y hy',keep,dist x hx' y hy']

private theorem fits_ends (h : CanSubdivide) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) : Fits (insert 1 (insert 0 s)) := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | nonempty
  · obtain ⟨P,unit⟩ := ATG.Geo.unit_pair (show false ≠ true by decide)
    refine ⟨Bool,inferInstance,inferInstance,inferInstance,P,fun x => decide (x = 1),?_⟩
    intro x hx y hy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      norm_num [unit, P.wire_comm true false]
  obtain ⟨a,ha,largest⟩ := s.exists_max_image id nonempty
  let u := insert 0 (s.erase a)
  let t := insert 1 u
  have old : Fits t := ih _ (erase_ssubset ha) (fun x hx => hs x (mem_of_mem_erase hx))
  have reorder : insert 1 (insert 0 s) = insert a t := by
    unfold t u
    rw [insert_comm a,insert_comm a,insert_erase ha]
  rw [reorder]
  by_cases mem : a ∈ t
  · rwa [insert_eq_of_mem mem]
  have one : 1 ∈ t := mem_insert_self _ _
  obtain ⟨b,hb,best⟩ := u.exists_max_image id (insert_nonempty _ _)
  have bmem : b ∈ t := mem_insert_of_mem hb
  have ba : b < a := by
    refine lt_of_le_of_ne ?_ (fun e => mem (e ▸ bmem))
    rcases mem_insert.mp hb with rfl | hb
    · exact (hs a ha).1
    · exact largest b (mem_of_mem_erase hb)
  exact fits_insert h old bmem one ba (lt_of_le_of_ne (hs a ha).2 (fun e => mem (e.symm ▸ one)))
    (fun x hx => (mem_insert.mp hx).imp_right (best x))

/-- One point realizes the whole finite segment test at once. Its
ambient label set may also contain the endpoints 0 and 1. -/
theorem CanSubdivide.realize_unit_interval (h : CanSubdivide) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nontrivial ι)
      (P : ModularPoint ι) (f : ℝ → ι),
      (∀ x ∈ s, ∀ y ∈ s, P.wire (f x) (f y) = |x-y|) ∧
      ∀ t ⊆ s, ∀ ht : t.Nonempty, P.price (t.image f) = t.sup' ht id - t.inf' ht id := by
  obtain ⟨ι,_,_,_,P,f,wire⟩ := fits_ends h s hs
  have sub : s ⊆ insert 1 (insert (0:ℝ) s) :=
    (subset_insert _ _).trans (subset_insert _ _)
  have wire' (x) (hx : x ∈ s) (y) (hy : y ∈ s) := wire x (sub hx) y (sub hy)
  refine ⟨ι,inferInstance,inferInstance,inferInstance,P,f,wire',?_⟩
  intro t ts ht
  let g (i : ι) := P.wire i (f 0)
  have val (x) (hx : x ∈ t) : g (f x) = x := by
    unfold g
    rw [wire x (sub (ts hx)) 0 (by simp),sub_zero,abs_of_nonneg (hs x (ts hx)).1]
  have line : ∀ i ∈ t.image f, ∀ j ∈ t.image f, P.wire i j = |g i - g j| := by
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [val x hx,val y hy,wire' x (ts hx) y (ts hy)]
  rw [P.price_eq_span (ht.image f) g line,sup'_image,inf'_image]
  exact congrArg₂ (· - ·) (sup'_congr ht rfl val) (inf'_congr ht rfl val)

#print axioms CanSubdivide.realize_unit_interval
end ATG.Precision.ModularPoint
