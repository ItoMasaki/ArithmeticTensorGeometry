import WireOptimum

/-! Local feasibility, compactness and testing for the family that
obeys the same positivity and gathering conditions as the images.
No consistency of the chosen local witnesses is required. -/
noncomputable section
namespace ATG.Wire
open Finset
variable {E T : Type} [PseudoMetricSpace E] [DecidableEq T]

namespace System
variable (S : System E T)

def Feasible : Prop :=
  ∀ U, ∃ h, S.Image U h ∧ ∀ x ∈ U, ∀ y ∈ U, h (S.wire x y) = dist x y

def Approximate : Prop :=
  ∀ U, ∀ ε : ℝ, 0 < ε → ∃ h, S.Image U h ∧
    ∀ x ∈ U, ∀ y ∈ U, dist x y - h (S.wire x y) ≤ ε

theorem feasible_approx (ok : S.Feasible) : S.Approximate := by
  intro U ε he
  obtain ⟨h,im,eq⟩ := ok U
  refine ⟨h,im,fun x hx y hy => ?_⟩
  rw [eq x hx y hy, sub_self]
  exact he.le

theorem image_closed (U : Finset E) : IsClosed {h | S.Image U h} := by
  have eq : {h | S.Image U h} = S.localTests U ∩
      {h | ∀ t, S.sites t ⊆ U → 0 ≤ h t} ∩
      {h | ∀ o ∈ U, ∀ t, S.sites t ⊆ U →
        h t ≤ ∑ x ∈ S.sites t, S.load t x * h (S.wire x o)} := by
    ext h
    exact ⟨fun im => ⟨⟨im.tests,im.nonnegative⟩,im.gather⟩,
      fun m => ⟨m.1.1,m.1.2,m.2⟩⟩
  rw [eq]
  simp only [Set.setOf_forall]
  exact ((S.tests_closed U).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply _))).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply _)
        (continuous_finset_sum _ fun _ _ => continuous_const.mul (continuous_apply _)))

theorem pack_image [DecidableEq E] {U : Finset E} {h : T → ℝ} (im : S.Image U h)
    {o : E} (ho : o ∈ U) :
    ∃ k ∈ S.box o, S.Image U k ∧ (∀ t, S.sites t ⊆ U → h t = k t) ∧
      ∀ x ∈ U, ∀ y ∈ U, h (S.wire x y) = k (S.wire x y) := by
  obtain ⟨k,hk,ok,eq⟩ := S.pack im ho
  have wires (x) (hx : x ∈ U) (y) (hy : y ∈ U) : h (S.wire x y) = k (S.wire x y) := by
    apply eq
    intro z hz
    rcases S.ends x y z hz with rfl | rfl <;> assumption
  refine ⟨k,hk,⟨ok,fun t ht => (im.nonnegative t ht).trans_eq (eq t ht),?_⟩,eq,wires⟩
  intro a ha t ht
  rw [← eq t ht]
  refine (im.gather a ha t ht).trans_eq (sum_congr rfl fun x hx => ?_)
  rw [wires x (ht hx) a ha]

/-- Closed configurations with all pairwise distance drops at most 1/n
when n is positive. At n = 0 only the image conditions remain. -/
private def approxSet (i : Finset E × ℕ) : Set (T → ℝ) :=
  {h | S.Image i.1 h} ∩ {h | ∀ x ∈ i.1, ∀ y ∈ i.1, i.2 * (dist x y - h (S.wire x y)) ≤ 1}

private theorem approx_closed (i : Finset E × ℕ) : IsClosed (S.approxSet i) := by
  apply (S.image_closed i.1).inter
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le
      (continuous_const.mul (continuous_const.sub (continuous_apply _))) continuous_const

theorem glue (o : E) (ok : S.Approximate) :
    ∃ h, (∀ U, S.Image U h) ∧ ∀ x y, h (S.wire x y) = dist x y := by
  classical
  have fip (u : Finset (Finset E × ℕ)) :
      (S.box o ∩ ⋂ i ∈ u, S.approxSet i).Nonempty := by
    let U := insert o (u.sup Prod.fst)
    let n := u.sup Prod.snd
    obtain ⟨h,im,near⟩ := ok U (1/((n:ℝ)+1)) (by positivity)
    obtain ⟨k,hk,imk,_,wires⟩ := S.pack_image im (show o ∈ U from mem_insert_self _ _)
    refine ⟨k,hk,Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    have sub : i.1 ⊆ U := fun _ hx =>
      mem_insert_of_mem ((show i.1 ⊆ u.sup Prod.fst from le_sup (f := Prod.fst) hi) hx)
    have hn : (i.2 : ℝ) ≤ n := Nat.cast_le.mpr (le_sup (f := Prod.snd) hi)
    refine ⟨S.restrict sub imk,?_⟩
    intro x hx y hy
    rw [← wires x (sub hx) y (sub hy)]
    refine (mul_le_mul_of_nonneg_left (near x (sub hx) y (sub hy)) (Nat.cast_nonneg i.2)).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    linarith
  obtain ⟨h,_,all⟩ := (S.compact_box o).inter_iInter_nonempty S.approxSet S.approx_closed fip
  have test (U) (n : ℕ) := Set.mem_iInter.mp all (U,n)
  have image (U) : S.Image U h := (test U 0).1
  refine ⟨h,image,fun x y => ?_⟩
  have short := ((S.tests_iff {x,y} h).mp (image _).tests).2 x (by simp) y (by simp)
  apply short.eq_or_lt.elim id
  intro lt
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(dist x y - h (S.wire x y)))
  exact False.elim (not_le_of_gt ((div_lt_iff₀ (sub_pos.mpr lt)).mp hn)
    ((test {x,y} n).2 x (by simp) y (by simp)))
end System

namespace Atlas
variable {S : System E T} (A : Atlas S)

/-- Flats satisfying the physical constraints already demanded on images. -/
def Admissible (h : T → ℝ) : Prop :=
  A.Flat h ∧ (∀ t, 0 ≤ h t) ∧
    (∀ o t, h t ≤ ∑ x ∈ S.sites t, S.load t x * h (S.wire x o))

theorem admissible_iff (h : T → ℝ) : A.Admissible h ↔
    (∀ U, S.Image U h) ∧ ∀ x y, h (S.wire x y) = dist x y := by
  classical
  constructor
  · rintro ⟨flat,nonneg,gather⟩
    refine ⟨fun U => ⟨(S.tests_iff U h).mpr ?_,fun t _ => nonneg t,fun o _ t _ => gather o t⟩,
      flat.2.2⟩
    exact ⟨fun r hr _ => ((A.flat_iff h).mp flat).1 r hr,fun x _ y _ => (flat.2.2 x y).le⟩
  · rintro ⟨im,eq⟩
    refine ⟨(A.flat_iff h).mpr (S.recover (fun U => (im U).tests) ?_),
      fun t => (im _).nonnegative t (Subset.refl _),fun o t =>
        (im (insert o (S.sites t))).gather o (mem_insert_self _ _) t (subset_insert _ _)⟩
    intro U
    simp [loss,eq]

theorem exists_iff_approximate (o : E) : (∃ h, A.Admissible h) ↔ S.Approximate := by
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨im,eq⟩ := (A.admissible_iff h).mp hh
    exact S.feasible_approx (fun U => ⟨h,im U,fun x _ y _ => eq x y⟩)
  · intro ok
    obtain ⟨h,hh⟩ := S.glue o ok
    exact ⟨h,(A.admissible_iff h).mpr hh⟩

theorem exists_iff_feasible (o : E) : (∃ h, A.Admissible h) ↔ S.Feasible := by
  constructor
  · rintro ⟨h,hh⟩ U
    obtain ⟨im,eq⟩ := (A.admissible_iff h).mp hh
    exact ⟨h,im U,fun x _ y _ => eq x y⟩
  · exact fun ok => (A.exists_iff_approximate o).mpr (S.feasible_approx ok)

theorem compact_admissible (o : E) : IsCompact {h | A.Admissible h} := by
  have closed : IsClosed {h | A.Admissible h} := by
    simp_rw [A.admissible_iff]
    simp only [Set.setOf_and,Set.setOf_forall]
    exact (isClosed_iInter S.image_closed).inter (isClosed_iInter fun x =>
      isClosed_iInter fun y => isClosed_eq (continuous_apply _) continuous_const)
  apply (S.compact_box o).of_isClosed_subset closed
  rintro h ⟨flat,nonneg,gather⟩ t
  refine ⟨nonneg t,(gather o t).trans_eq ?_⟩
  simp only [System.budget, flat.2.2]

def admissibleOptimum (t : T) : ℝ := sSup ((fun h => h t) '' {h | A.Admissible h})

theorem attained_of_approximate (o : E) (feas : S.Approximate) (t : T) :
    ∃ h, A.Admissible h ∧ h t = A.admissibleOptimum t ∧ ∀ k, A.Admissible k → k t ≤ h t := by
  obtain ⟨h,ok,top⟩ := (A.compact_admissible o).exists_isMaxOn
    ((A.exists_iff_approximate o).mpr feas) (continuous_apply t).continuousOn
  refine ⟨h,ok,?_,fun k hk => top hk⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨h,ok,rfl⟩,by rintro _ ⟨k,hk,rfl⟩; exact top hk⟩

theorem admissible_inclusion (U : Finset E) {h : T → ℝ} (ok : A.Admissible h) :
    A.Pullback U (fun x => (x : E)) h :=
  ⟨fun _ _ => le_rfl,fun x y => ok.1.2.2 x y,⟨fun C hc _ => ok.1.1 C hc,
   fun r hr _ => ok.1.2.1 r hr⟩,fun t _ => ok.2.1 t,fun o _ t _ => ok.2.2 o t⟩

/-- Relate the new family to the original whenever the atlas supplies
the two structural inequalities on all flat evaluations. -/
theorem agree (g : A.Gathering) (t : T) : A.admissibleOptimum t = A.optimum t := by
  have eq : {h | A.Admissible h} = {h | A.Flat h} := by
    ext h
    exact ⟨fun ok => ok.1,fun ok => ⟨ok,g.nonnegative h ok,g.move h ok⟩⟩
  rw [admissibleOptimum,eq,optimum]

#print axioms System.glue
#print axioms exists_iff_feasible
#print axioms exists_iff_approximate
#print axioms compact_admissible
#print axioms attained_of_approximate

section
variable [DecidableEq E]

/-- Positivity and gathering are closed local constraints. Enforcing both
throughout compactness permits the bound to range over admissible flats
only, even for an atlas with unrelated unconstrained coordinates. -/
theorem transfer_admissible (t : T) (o : E) (seed : Finset E) {b b' : ℝ} (gap : b < b')
    (flat : ∀ h, A.Admissible h → h t ≤ b) :
    ∃ U, seed ⊆ U ∧ o ∈ U ∧ S.sites t ⊆ U ∧
      ∃ n : ℕ, ∀ h, S.Image U h → h t ≤ b' + n * loss S.wire U h := by
  obtain ⟨U,sub,n,bound⟩ := finite_penalty (S.compact_box o) (fun U => {h | S.Image U h})
    S.image_closed (fun _ _ inc _ im => S.restrict inc im)
    (loss S.wire) (loss_continuous S.wire)
    (fun U h _ im => loss_nonneg _ _ _ ((S.tests_iff U h).mp im.tests).2)
    (fun U V inc h _ im => loss_mono _ inc _ ((S.tests_iff V h).mp im.tests).2)
    (fun h => h t) (continuous_apply _) gap
    (fun h _ im hz => flat h ((A.admissible_iff h).mpr
      ⟨im,(S.recover (fun U => (im U).tests) hz).2⟩)) (insert o (seed ∪ S.sites t))
  have ho := sub (mem_insert_self _ _)
  have ht : S.sites t ⊆ U := fun x hx => sub (mem_insert_of_mem (mem_union_right _ hx))
  refine ⟨U,fun x hx => sub (mem_insert_of_mem (mem_union_left _ hx)),ho,ht,n,?_⟩
  intro h im
  obtain ⟨k,hk,ok,eq,wires⟩ := S.pack_image im ho
  have hloss : loss S.wire U h = loss S.wire U k := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [wires x hx y hy]
  rw [eq t ht,hloss]
  exact bound k hk ok

theorem simultaneous_admissible {I : Type} [Fintype I] (t : I → T) (o : E) (seed : Finset E)
    (b : I → ℝ) {ε : ℝ} (he : 0 < ε)
    (flat : ∀ i h, A.Admissible h → h (t i) ≤ b i) :
    ∃ V, seed ⊆ V ∧ o ∈ V ∧ (∀ i, S.sites (t i) ⊆ V) ∧
      ∃ m : ℕ, ∀ h, S.Image V h → ∀ i,
        h (t i) + m * imageCost S.wire V h ≤ b i + ε + m * cost V := by
  choose U hU using fun i =>
    A.transfer_admissible (t i) o seed (lt_add_of_pos_right (b i) he) (flat i)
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

/-- No nonemptiness hypothesis is required for the quantified statement.
A flat that exceeds b supplies an explicit counterexample to testing via
the inclusion into the source. -/
theorem bound_iff_tests (o : E) (seed : Finset E) (t : T) (b : ℝ) :
    (∀ h, A.Admissible h → h t ≤ b) ↔ A.Tested o seed t b := by
  constructor
  · intro hb ε he
    obtain ⟨V,sub,ho,cov,m,test⟩ := A.simultaneous_admissible (fun _ : Unit => t) o seed
      (fun _ => b) he (fun _ => hb)
    refine ⟨V,sub,ho,cov (),m,?_⟩
    intro Y inst f h p
    rw [A.mappedCost_eq p]
    exact test h (A.image p) ()
  · intro tests h ok
    by_contra! bad
    obtain ⟨V,_,_,_,m,test⟩ := tests ((h t-b)/2) (by linarith)
    have inc := A.admissible_inclusion V ok
    have eq : imageCost S.wire V h = cost V := by simp only [imageCost,cost,ok.1.2.2]
    have exactTest := test E _ h inc
    rw [A.mappedCost_eq inc,eq] at exactTest
    linarith

theorem admissibleOptimum_iff_tests (o : E) (seed : Finset E)
    (feas : S.Approximate) (t : T) (b : ℝ) :
    A.admissibleOptimum t ≤ b ↔ A.Tested o seed t b := by
  obtain ⟨h,ok,eq,top⟩ := A.attained_of_approximate o feas t
  rw [← A.bound_iff_tests]
  exact ⟨fun hb k hk => (top k hk).trans (eq.trans_le hb), fun hp => eq.symm.trans_le (hp h ok)⟩

#print axioms agree
#print axioms transfer_admissible
#print axioms simultaneous_admissible
#print axioms bound_iff_tests
#print axioms admissibleOptimum_iff_tests
end

open scoped Classical in
/-- The value −∞ distinguishes an infeasible atlas from a flat attaining
zero. The isLUB theorem below specifies this value independently. -/
def extendedOptimum (t : T) : WithBot ℝ :=
  if ∃ h, A.Admissible h then ↑(A.admissibleOptimum t) else ⊥

theorem extended_isLUB (o : E) (t : T) :
    IsLUB ((fun h => (h t : WithBot ℝ)) '' {h | A.Admissible h}) (A.extendedOptimum t) := by
  by_cases ex : ∃ h, A.Admissible h
  · obtain ⟨h,ok,eq,top⟩ := A.attained_of_approximate o ((A.exists_iff_approximate o).mp ex) t
    rw [extendedOptimum,if_pos ex,← eq]
    apply IsGreatest.isLUB
    exact ⟨⟨h,ok,rfl⟩,by rintro _ ⟨k,hk,rfl⟩; exact WithBot.coe_le_coe.mpr (top k hk)⟩
  · rw [extendedOptimum,if_neg ex]
    exact ⟨by rintro _ ⟨k,hk,rfl⟩; exact (ex ⟨k,hk⟩).elim,fun _ _ => bot_le⟩

/-- An empty family is witnessed by one finite obstruction with a
strictly positive distance gap, including the case of no local image. -/
theorem obstruction (o : E) (t : T) : A.extendedOptimum t = ⊥ ↔
    ∃ U, ∃ ε : ℝ, 0 < ε ∧ ∀ h, S.Image U h →
      ∃ x ∈ U, ∃ y ∈ U, ε < dist x y - h (S.wire x y) := by
  have empty : A.extendedOptimum t = ⊥ ↔ ¬ S.Approximate := by
    rw [extendedOptimum, ← A.exists_iff_approximate o]
    split <;> simp_all
  rw [empty, System.Approximate]
  push_neg
  rfl

theorem extended_agree (o : E) (g : A.Gathering) (feas : S.Approximate) (t : T) :
    A.extendedOptimum t = ↑(A.optimum t) := by
  rw [extendedOptimum,if_pos ((A.exists_iff_approximate o).mpr feas),A.agree g]

theorem extended_iff_tests [DecidableEq E] (o : E) (seed : Finset E) (t : T) (b : ℝ) :
    A.extendedOptimum t ≤ ↑b ↔ A.Tested o seed t b := by
  rw [← A.bound_iff_tests]
  obtain ⟨upper,least⟩ := A.extended_isLUB o t
  constructor
  · exact fun h k hk => WithBot.coe_le_coe.mp ((upper ⟨k,hk,rfl⟩).trans h)
  · intro hp
    apply least
    rintro _ ⟨k,hk,rfl⟩
    exact WithBot.coe_le_coe.mpr (hp k hk)

#print axioms extended_isLUB
#print axioms obstruction
#print axioms extended_agree
#print axioms extended_iff_tests
end Atlas
end ATG.Wire
