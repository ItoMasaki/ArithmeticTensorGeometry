import MixedLabels
import PartitionFour

/-! Split an agreeing reading into internal and crossing labels. Each
choice of internal labels fixes one identity minor. The mixed entries of
all those minors are disjoint, and their diagonals exhaust the support. -/
noncomputable section
namespace ATG.Geo
open ATG.Slices ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem label_minors (L : Finset (Fin 4)) (S : I → Finset (Fin 4)) (t : I → ℕ) :
    let X := (target S t).entries
    ∃ (H D : Type) (_ : Fintype H) (_ : Fintype D) (_ : DecidableEq D)
      (u : H → D → Key (target S t).axis),
      Fintype.card D = 2 ^ ATG.Partition.cutBits S t L ∧
      (∀ h i j, X (mix L (u h i) (u h j)) = if i = j then 1 else 0) ∧
      Function.Injective (fun z : H × D × D => mix L (u z.1 z.2.1) (u z.1 z.2.2)) ∧
      mass (fun a => (X a : ℝ)) = (Fintype.card H : ℝ) * Fintype.card D := by
  intro X
  let H := (p : {p // ¬Cross L (S p) ∧ (S p).Nonempty}) → Fin (2^t p.val)
  let D := (p : {p // Cross L (S p)}) → Fin (2^t p.val)
  let u (h : H) (d : D) : Key (target S t).axis := fun s p hs =>
    if e : Cross L (S p) then d ⟨p,e⟩ else h ⟨p,e,⟨s,hs⟩⟩
  have minor (h : H) (i j : D) : X (mix L (u h i) (u h j)) = if i = j then 1 else 0 := by
    have test : Agree S (fun p => 2^t p) (mix L (u h i) (u h j)) ↔ i = j := by
      constructor
      · intro ok
        funext p
        obtain ⟨a,ha,left⟩ := p.property.1
        obtain ⟨b,hb,right⟩ := p.property.2
        simpa [u,mix,left,right,p.property] using ok p.val a b ha hb
      · rintro rfl p a b ha hb
        simp [mix,u]
    change (if Agree S _ _ then _ else _) = _
    simp only [test]
  have inj : Function.Injective (fun z : H × D × D => mix L (u z.1 z.2.1) (u z.1 z.2.2)) := by
    rintro ⟨h,i,j⟩ ⟨g,k,l⟩ eq
    have read (p) (a) (ha : a ∈ S p) := congrFun (congrFun (congrFun eq a) p) ha
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext p
      obtain ⟨a,ha⟩ := p.property.2
      by_cases side : a ∈ L <;> simpa [mix,u,side,p.property.1] using read p.val a ha
    · funext p
      obtain ⟨a,ha,left⟩ := p.property.1
      simpa [mix,u,left,p.property] using read p.val a ha
    · funext p
      obtain ⟨a,ha,right⟩ := p.property.2
      simpa [mix,u,right,p.property] using read p.val a ha
  refine ⟨H,D,inferInstance,inferInstance,inferInstance,u,?_,minor,inj,?_⟩
  · unfold D
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin,prod_pow_eq_pow_sum,ATG.Partition.cutBits]
    congr 1
    rw [← sum_filter, sum_subtype (univ.filter (fun i => Cross L (S i)))
      (p := fun i => Cross L (S i)) (by simp)]
  · let diag := fun z : H × D => mix L (u z.1 z.2) (u z.1 z.2)
    have injective : Function.Injective diag := by
      intro x y heq
      have e := inj (a₁ := (x.1,x.2,x.2)) (a₂ := (y.1,y.2,y.2)) heq
      exact congrArg (fun z : H × D × D => (z.1,z.2.1)) e
    calc
      _ = ∑ _ : H × D, (1 : ℝ) := by
        symm
        apply Fintype.sum_of_injective diag injective
        · intro x outside
          have bad : ¬Agree S (fun p => 2^t p) x := by
            intro ok
            let h : H := fun p => x p.property.2.choose p.val p.property.2.choose_spec
            let d : D := fun p => x p.property.1.choose p.val p.property.1.choose_spec.1
            apply outside
            refine ⟨(h,d),?_⟩
            funext s p hs
            simp only [diag,mix,ite_self,u]
            split <;> exact ok _ _ _ _ _
          simp [X,target,labels,bad]
        · intro z
          simp [diag,minor]
      _ = _ := by simp

/-- Pinning private labels leaves every crossing bit in the minor.
The size and the number of disjoint minors both multiply under powers. -/
theorem four_minors (L : Finset (Fin 4)) (T : I → Finset (Fin 4)) (t : I → ℕ) (m : ℕ) :
    let X := power (target (core T) t).entries m
    ∃ (H D : Type) (_ : Fintype H) (_ : Fintype D) (_ : DecidableEq D)
      (u : H → D → Key (Axis (target (core T) t).axis m)),
      Fintype.card D = (2 ^ ATG.Partition.cutBits T t L)^m ∧
      (∀ h i j, X (mix L (u h i) (u h j)) = if i = j then 1 else 0) ∧
      Function.Injective (fun z : H × D × D => mix L (u z.1 z.2.1) (u z.1 z.2.2)) ∧
      mass (fun a => (X a : ℝ)) = (Fintype.card H : ℝ) * Fintype.card D := by
  intro X
  obtain ⟨H,D,_,_,_,u,card,minor,inj,energy⟩ := label_minors L (core T) t
  let v (h : Fin m → H) (i : Fin m → D) : Key (Axis (target (core T) t).axis m) :=
    fun s r => u (h r) (i r) s
  have read (h i j) (r : Fin m) : (fun s => mix L (v h i) (v h j) s r) =
      mix L (u (h r) (i r)) (u (h r) (j r)) := by
    funext s
    by_cases side : s ∈ L <;> simp [mix,v,side]
  refine ⟨Fin m → H,Fin m → D,inferInstance,inferInstance,inferInstance,v,?_,?_,?_,?_⟩
  · have same (p : I) : Cross L (core T p) ↔ Cross L (T p) := by
      by_cases large : 2 ≤ (T p).card
      · rw [core,if_pos large]
      have no : ¬Cross L (T p) := by
        rintro ⟨⟨a,ha,left⟩,b,hb,right⟩
        exact large (one_lt_card.mpr ⟨a,ha,b,hb,fun e => right (e ▸ left)⟩)
      rw [core,if_neg large]
      exact iff_of_false (by simp [Cross]) no
    simp only [Fintype.card_fun,Fintype.card_fin,card,ATG.Partition.cutBits,same]
  · intro h i j
    simp only [X,power,read,minor]
    by_cases eq : i = j
    · simp [eq]
    rw [if_neg eq]
    obtain ⟨r,ne⟩ := Function.ne_iff.mp eq
    exact prod_eq_zero (mem_univ r) (if_neg ne)
  · rintro ⟨h,i,j⟩ ⟨g,k,l⟩ eq
    have e (r : Fin m) : (h r,i r,j r) = (g r,k r,l r) := by
      apply inj
      dsimp only
      rw [← read h i j r,← read g k l r]
      exact congrArg (fun x : Key (Axis (target (core T) t).axis m) => fun s => x s r) eq
    exact Prod.ext (funext fun r => congrArg Prod.fst (e r))
      (Prod.ext (funext fun r => congrArg (fun z => z.2.1) (e r))
        (funext fun r => congrArg (fun z => z.2.2) (e r)))
  · simp only [X,mass_power,energy,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_pow]

#print axioms four_minors
end ATG.Geo
