import GeoSupply
import GeoPower

/-! Separate the branch words before choosing cuts. The tensor for a
word is independent of the cut, but its block alphabet need not be. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

namespace Branch
variable {ι I : Type} (S : I → Finset ι) (x : I → ℕ) (k : ℕ)

private def part (p : I) : Tensor (SupplyAxis S x k) :=
  fun u => if ∃ j v, ∀ i, u i = word S x k j p v i then 1 else 0

private theorem partition [Nonempty ι] [Fintype I] (u : Key (SupplyAxis S x k)) :
    (supply S x k).entries u = ∑ p, part S x k p u := by
  dsimp only [supply,part]
  split
  · rename_i h
    obtain ⟨j,p,v,hv⟩ := h
    rw [sum_eq_single p,if_pos ⟨j,v,hv⟩]
    · intro q _ ne
      apply if_neg
      rintro ⟨j',v',hv'⟩
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ne (congrArg (fun a => a.2.1) ((hv' i).symm.trans (hv i)))
    · simp
  · rename_i h
    symm
    apply sum_eq_zero
    intro p _
    apply if_neg
    rintro ⟨j,v,hv⟩
    exact h ⟨j,p,v,hv⟩

private abbrev Letter (L : Finset ι) (p : I) :=
  Fin (2^k) × (Cross L (S p) → Fin (2^x p))

private theorem letter_size (L : Finset ι) (p : I) :
    Fintype.card (Letter S x k L p) = 2^k * 2^(if Cross L (S p) then x p else 0) := by
  unfold Letter
  rw [Fintype.card_prod,Fintype.card_fin]
  congr 1
  by_cases h : Cross L (S p)
  · rw [if_pos h]
    let e : (Cross L (S p) → Fin (2^x p)) ≃ Fin (2^x p) :=
      ⟨fun f => f h,fun a _ => a,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  · rw [if_neg h,pow_zero]
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨fun _ => ⟨0,by positivity⟩,fun f => funext fun i => False.elim (h i)⟩

variable [DecidableEq ι] [Fintype ι]

private def partBlocks (L : Finset ι) (hc : Cross L univ) (p : I) :
    Blocks L (part S x k p) (Letter S x k L p) := by
  let i := hc.1.choose
  have hi : i ∈ L := hc.1.choose_spec.2
  let tag (a : Letter S x k L p) : Code S L x k := (a.1,⟨p,a.2⟩)
  let test U u a := side S L x k U u (tag a)
  have uniq {u a b} (ha : test L u a) (hb : test L u b) : a = b := by
    have he := Branch.unique ⟨i,hi⟩ (fun _ h => h.1) ha hb
    have first := congrArg Prod.fst he
    have second := (Sigma.mk.inj (congrArg Prod.snd he)).2
    exact Prod.ext first (eq_of_heq second)
  refine ⟨fun u a => if test L u a then 1 else 0,
    fun v a => if test Lᶜ v a then 1 else 0,?_,?_,?_⟩
  · intro u a
    dsimp only
    split
    · exact Height.one _
    · exact Height.zero _
  · intro v a
    dsimp only
    split
    · exact Height.one _
    · exact Height.zero _
  · intro u v
    dsimp only [part]
    split
    · rename_i h
      obtain ⟨j,z,hz⟩ := h
      let a : Letter S x k L p := (j,fun _ => z)
      have hl : test L u a := ⟨j,p,z,rfl,fun l h => by simpa only [mix,if_pos h] using hz l⟩
      have hr : test Lᶜ v a :=
        ⟨j,p,z,rfl,fun l h => by simpa only [mix,if_neg (mem_compl.mp h)] using hz l⟩
      rw [sum_eq_single a,if_pos hl,if_pos hr,one_mul]
      · intro b _ ne
        rw [if_neg (fun h => ne (uniq h hl)),zero_mul]
      · simp
    · rename_i no
      symm
      apply sum_eq_zero
      intro a _
      by_cases hl : test L u a
      · have hr : ¬ test Lᶜ v a := by
          intro h
          obtain ⟨j,q,z,hz⟩ := Branch.glue hl h
          obtain ⟨j',p',z',e,hz'⟩ := hl
          have hp : p' = p := congrArg (fun c => c.2.1) e
          have hq : q = p' := congrArg (fun c => c.2.1)
            ((hz i).symm.trans (by rw [mix,if_pos hi,hz' i hi]))
          subst p' q
          exact no ⟨j,z,hz⟩
        rw [if_neg hr,mul_zero]
      · rw [if_neg hl,zero_mul]

end Branch

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype I] [DecidableEq I]

open Branch in
omit [DecidableEq I] in
theorem supply_words (S : I → Finset ι) (x : I → ℕ) (k n : ℕ)
    (L : (Fin n → I) → Finset ι) (hc : ∀ w, Cross (L w) univ) :
    ∃ (Y : (Fin n → I) → Tensor (Axis (supply S x k).axis n))
      (β : (Fin n → I) → Type) (_ : ∀ w, Fintype (β w)),
      (∀ y, power (supply S x k).entries n y = ∑ w, Y w y) ∧
      (∀ w, Fintype.card (β w) = ∏ j, (2^k * 2^(if Cross (L w) (S (w j)) then x (w j) else 0))) ∧
      ∀ w, Nonempty (Blocks (L w) (Y w) (β w)) := by
  let Y (w : Fin n → I) : Tensor (Axis (supply S x k).axis n) :=
    fun y => ∏ j, part S x k (w j) (fun i => y i j)
  let β (w : Fin n → I) := (j : Fin n) → Letter S x k (L w) (w j)
  refine ⟨Y,β,fun _ => inferInstance,?_,?_,?_⟩
  · intro y
    calc
      _ = ∏ j, ∑ p, part S x k p (fun i => y i j) :=
        prod_congr rfl fun _ _ => Branch.partition S x k _
      _ = _ := Fintype.prod_sum _
  · intro w
    unfold β
    rw [Fintype.card_pi]
    exact prod_congr rfl fun j _ => letter_size S x k (L w) (w j)
  · intro w
    let m := fun j => partBlocks S x k (L w) (hc w) (w j)
    refine ⟨⟨fun y a => ∏ j, (m j).left (fun i => y i j) (a j),
      fun y a => ∏ j, (m j).right (fun i => y i j) (a j),?_,?_,?_⟩⟩
    · intro y a
      simpa using Height.prod (fun j => (m j).hl (fun i => y i j) (a j))
    · intro y a
      simpa using Height.prod (fun j => (m j).hr (fun i => y i j) (a j))
    · intro u v
      have eq (j : Fin n) : (fun i => mix (L w) u v i j) =
          mix (L w) (fun i => u i j) (fun i => v i j) := by
        funext i
        by_cases hi : i ∈ L w <;> simp [mix,hi]
      simp only [Y,eq,fun j => (m j).entry]
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun _ _ => prod_mul_distrib

#print axioms supply_words
end ATG.Geo
