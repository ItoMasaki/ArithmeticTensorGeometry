import GeoCut

/-! A cut sees the common selector and branch tag on both sides.
The within-branch label is shared only when the support crosses the cut. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

namespace Branch

variable {ι I : Type} [DecidableEq ι] (S : I → Finset ι) (L : Finset ι)
    (x : I → ℕ) (k : ℕ)

abbrev Code := Fin (2^k) × Σ p : I, (Cross L (S p) → Fin (2^x p))

def code (j : Fin (2^k)) (p : I) (v : Fin (2^x p)) : Code S L x k :=
  (j,⟨p,fun _ => v⟩)

def word (j : Fin (2^k)) (p : I) (v : Fin (2^x p)) : Key (SupplyAxis S x k) :=
  fun _ => (j,⟨p,fun _ => v⟩)

def side (U : Finset ι) (u : Key (SupplyAxis S x k)) (a : Code S L x k) : Prop :=
  ∃ j p v, code S L x k j p v = a ∧ ∀ i ∈ U, u i = word S x k j p v i

variable {S L x k}

omit [DecidableEq ι] in
theorem exists_word (a : Code S L x k) :
    ∃ j p v, code S L x k j p v = a := by
  obtain ⟨j,p,f⟩ := a
  by_cases h : Cross L (S p)
  · exact ⟨j,p,f h,rfl⟩
  · refine ⟨j,p,⟨0,by positivity⟩,?_⟩
    unfold code
    congr 2
    funext z
    exact False.elim (h z)

omit [DecidableEq ι] in
theorem unique {U : Finset ι} (hu : U.Nonempty)
    (hit : ∀ p, Cross L (S p) → ∃ i ∈ S p, i ∈ U)
    {u : Key (SupplyAxis S x k)} {a b : Code S L x k}
    (ha : side S L x k U u a) (hb : side S L x k U u b) : a = b := by
  obtain ⟨j,p,v,rfl,hv⟩ := ha
  obtain ⟨j',p',v',rfl,hv'⟩ := hb
  have eq (i) (hi : i ∈ U) := (hv i hi).symm.trans (hv' i hi)
  obtain ⟨o,ho⟩ := hu
  have hj : j = j' := congrArg Prod.fst (eq o ho)
  have hp : p = p' := congrArg (fun a => a.2.1) (eq o ho)
  subst j' p'
  unfold code
  congr 2
  funext c
  obtain ⟨i,hi,hU⟩ := hit p c
  have same := congrArg Prod.snd (eq i hU)
  have he := eq_of_heq (Sigma.mk.inj same).2
  exact congrFun he hi

variable [Fintype ι]

theorem glue {u v : Key (SupplyAxis S x k)} {a : Code S L x k}
    (hu : side S L x k L u a) (hv : side S L x k Lᶜ v a) :
    ∃ j p w, ∀ i, mix L u v i = word S x k j p w i := by
  obtain ⟨j,p,w,rfl,ew⟩ := hu
  obtain ⟨j',p',w',eq,ew'⟩ := hv
  have hj : j' = j := congrArg Prod.fst eq
  have hp : p' = p := congrArg (fun a => a.2.1) eq
  subst j' p'
  by_cases h : Cross L (S p)
  · have he := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd eq)).2
    have hw : w' = w := congrFun he h
    subst w'
    refine ⟨j,p,w,fun i => ?_⟩
    by_cases hi : i ∈ L
    · simp [mix,hi,ew i hi]
    · simp [mix,hi,ew' i (mem_compl.mpr hi)]
  have vac (i) (hi : i ∉ S p) : word S x k j p w i = word S x k j p w' i := by
    unfold word
    congr 2
    funext z
    exact False.elim (hi z)
  by_cases left : ∃ i ∈ S p, i ∈ L
  · refine ⟨j,p,w,fun i => ?_⟩
    by_cases hi : i ∈ L
    · simp [mix,hi,ew i hi]
    · rw [mix,if_neg hi,ew' i (mem_compl.mpr hi)]
      exact (vac i (fun z => h ⟨left,i,z,hi⟩)).symm
  · refine ⟨j,p,w',fun i => ?_⟩
    by_cases hi : i ∈ L
    · rw [mix,if_pos hi,ew i hi]
      exact vac i (fun z => left ⟨i,z,hi⟩)
    · simp [mix,hi,ew' i (mem_compl.mpr hi)]

variable [Fintype I]

omit [DecidableEq ι] [Fintype ι] in
theorem size (S : I → Finset ι) (L : Finset ι) (x : I → ℕ) (k : ℕ) :
    Fintype.card (Code S L x k) = 2^k * ∑ p, 2^(if Cross L (S p) then x p else 0) := by
  unfold Code
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  congr 1
  refine sum_congr rfl (fun p _ => ?_)
  by_cases h : Cross L (S p)
  · rw [if_pos h]
    let e : (Cross L (S p) → Fin (2^x p)) ≃ Fin (2^x p) :=
      ⟨fun f => f h,fun a _ => a,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  · rw [if_neg h,pow_zero]
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨fun _ => ⟨0,by positivity⟩,fun f => funext fun i => False.elim (h i)⟩

theorem active {u v : Key (SupplyAxis S x k)} :
    (supply S x k).entries (mix L u v) =
      if ∃ a, side S L x k L u a ∧ side S L x k Lᶜ v a then 1 else 0 := by
  have iff : (∃ j p w, ∀ i, mix L u v i = word S x k j p w i) ↔
      ∃ a, side S L x k L u a ∧ side S L x k Lᶜ v a := by
    constructor
    · rintro ⟨j,p,w,eq⟩
      refine ⟨code S L x k j p w,⟨j,p,w,rfl,fun i hi => ?_⟩,⟨j,p,w,rfl,fun i hi => ?_⟩⟩
      · simpa only [mix,if_pos hi] using eq i
      · simpa only [mix,if_neg (mem_compl.mp hi)] using eq i
    · rintro ⟨a,hl,hr⟩
      exact glue hl hr
  dsimp only [supply]
  split <;> rename_i e
  · exact (if_pos (iff.mp e)).symm
  · exact (if_neg (mt iff.mpr e)).symm

end Branch

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

open Branch in
/-- The selector survives every nontrivial cut. Each branch contributes
its full alphabet when it crosses, and exactly one symbol otherwise. -/
theorem supply_blocks (S : I → Finset ι) (L : Finset ι) (hc : Cross L univ)
    (x : I → ℕ) (k : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α),
      Fintype.card α = 2^k * ∑ i, 2^(if Cross L (S i) then x i else 0) ∧
      Nonempty (Minor L (supply S x k).entries α) ∧
      Nonempty (Blocks L (supply S x k).entries α) := by
  obtain ⟨⟨i,_,hi⟩,⟨j,_,hj⟩⟩ := hc
  have left : L.Nonempty := ⟨i,hi⟩
  have right : Lᶜ.Nonempty := ⟨j,mem_compl.mpr hj⟩
  have luniq {u : Key (SupplyAxis S x k)} {a b : Code S L x k}
      (ha : side S L x k L u a) (hb : side S L x k L u b) : a = b :=
    Branch.unique left (fun _ z => z.1) ha hb
  have runiq {u : Key (SupplyAxis S x k)} {a b : Code S L x k}
      (ha : side S L x k Lᶜ u a) (hb : side S L x k Lᶜ u b) : a = b :=
    Branch.unique right (by
      intro p z
      obtain ⟨i,hs,hn⟩ := z.2
      exact ⟨i,hs,mem_compl.mpr hn⟩) ha hb
  refine ⟨Code S L x k,inferInstance,inferInstance,Branch.size S L x k,?_,?_⟩
  · choose z p v hz using fun a : Code S L x k => exists_word a
    let read := fun a => word S x k (z a) (p a) (v a)
    have hs (a : Code S L x k) (U : Finset ι) : side S L x k U (read a) a :=
      ⟨z a,p a,v a,hz a,fun _ _ => rfl⟩
    refine ⟨⟨read,read,fun a b => ?_⟩⟩
    rw [Branch.active]
    by_cases e : a = b
    · subst b
      exact (if_pos ⟨a,hs a _,hs a _⟩).trans (if_pos rfl).symm
    · rw [if_neg e,if_neg]
      rintro ⟨c,hl,hr⟩
      exact e ((luniq (hs a _) hl).trans (runiq hr (hs b _)))
  · refine ⟨⟨fun u a => if side S L x k L u a then 1 else 0,
      fun u a => if side S L x k Lᶜ u a then 1 else 0,?_,?_,?_⟩⟩
    · intro u a
      dsimp only
      split
      · exact Height.one _
      · exact Height.zero _
    · intro u a
      dsimp only
      split
      · exact Height.one _
      · exact Height.zero _
    · intro u v
      dsimp only
      rw [Branch.active]
      split
      · rename_i yes
        obtain ⟨a,ha,hb⟩ := yes
        rw [sum_eq_single a,if_pos ha,if_pos hb,one_mul]
        · intro b _ ne
          rw [if_neg (fun h => ne (luniq h ha)),zero_mul]
        · simp
      · rename_i no
        symm
        apply sum_eq_zero
        intro a _
        by_cases h : side S L x k L u a
        · rw [if_neg (show ¬side S L x k Lᶜ v a from fun h' => no ⟨a,h,h'⟩),mul_zero]
        · rw [if_neg h,zero_mul]

#print axioms supply_blocks
end ATG.Geo
