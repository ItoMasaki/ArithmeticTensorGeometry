import PartitionContract
import PartitionFree

/-! The partition rank of a diagonal over an arbitrary field. Induct on
the active sites. At one site, annihilate all isolated factors, paying
at most one diagonal letter per such term. All other cuts stay proper. -/
noncomputable section
namespace ATG.Partition
open ATG.ModOrder ATG.Geo Finset
open scoped Classical

section Lower
variable {ι K D J : Type} [DecidableEq ι] [Field K] [Fintype D] [Fintype J]

private theorem diagonal_on (s : Finset ι) (b : ι) (hb : b ∈ s)
    (X : J → (ι → D) → K) (terms : ∀ j, Split s (X j))
    (eq : ∀ x, (if ∀ i ∈ s, x i = x b then 1 else 0) = ∑ j, X j x) :
    Fintype.card D ≤ Fintype.card J := by
  induction s using Finset.strongInductionOn generalizing D J with
  | _ s ih =>
    by_cases only : ∀ i ∈ s, i = b
    · haveI : IsEmpty J := by
        constructor
        intro j
        obtain ⟨L,R,_,_,⟨hl,⟨r,hr⟩,hd,hu⟩,_⟩ := (terms j).orient hb
        have e := only r (hu ▸ mem_union_right L hr)
        exact disjoint_left.mp hd hl (e ▸ hr)
      cases isEmpty_or_nonempty D with
      | inl h => simp
      | inr h =>
        obtain ⟨d⟩ := h
        have bad := eq (fun _ => d)
        simp at bad
    push_neg at only
    obtain ⟨a,ha,ne⟩ := only
    choose L R f g shape left right prod using fun j => (terms j).orient ha
    let solo (j : J) := (L j).erase a = ∅
    obtain ⟨U,v,size,ones,zero⟩ := free_rows
      (fun (j : {j // solo j}) (z : D) => f j.val (fun _ => z))
    have survive (j : {j // ¬ solo j}) : Split (s.erase a) (contract a U v (X j.val)) := by
      obtain ⟨hl,hr,hd,hu⟩ := shape j.val
      exact contract_split hl hr hd hu (left _) (right _) (prod _) j.property
    have step (x : ι → ↥U) : (if ∀ i ∈ s.erase a, x i = x b then 1 else 0) =
        ∑ j : {j // ¬ solo j}, contract a U v (X j.val) x := by
      rw [← contract_diagonal ha ne.symm ones x]
      calc
        _ = ∑ j, contract a U v (X j) x := by
          simp only [contract,eq,mul_sum]
          rw [sum_comm]
        _ = _ := by
          rw [← Fintype.sum_subtype_add_sum_subtype solo]
          suffices (∑ j : {j // solo j}, contract a U v (X j.val) x) = 0 by
            rw [this,zero_add]
          refine sum_eq_zero fun j _ => ?_
          obtain ⟨hl,_,hd,_⟩ := shape j.val
          exact contract_zero hl hd (left _) (right _) (prod _) j.property (zero j) x
    have bound := ih (s.erase a) (erase_ssubset ha) (mem_erase.mpr ⟨ne.symm,hb⟩)
      (fun j : {j // ¬ solo j} => contract a U v (X j.val)) survive
      (fun x => (ite_congr rfl (fun _ => rfl) (fun _ => rfl)).trans (step x))
    rw [Fintype.card_coe,Fintype.card_subtype_compl] at bound
    have le := Fintype.card_subtype_le solo
    omega

variable [Fintype ι] {A : ι → Type} {X : Key A → K} {L : J → Finset ι}

/-- A local diagonal restriction rules out shorter decompositions,
including decompositions that choose a different cut for each term. -/
theorem diagonal_lower (b : ι) (e : ∀ i, D → A i)
    (he : ∀ x : ι → D, X (fun i => e i (x i)) = if ∀ i, x i = x b then 1 else 0)
    (h : HasPartition X L) : Fintype.card D ≤ Fintype.card J := by
  obtain ⟨cut,f,g,hf,hg,eq⟩ := h.select (B := fun _ => D) e
  refine diagonal_on univ b (mem_univ _) (fun j x => f j x * g j x) ?_ ?_
  · intro j
    obtain ⟨⟨l,_,hl⟩,⟨r,_,hr⟩⟩ := cut j
    exact ⟨L j,(L j)ᶜ,f j,g j,⟨⟨l,hl⟩,⟨r,mem_compl.mpr hr⟩,
      disjoint_left.mpr fun _ hi hc => mem_compl.mp hc hi,union_compl _⟩,hf j,hg j,fun _ => rfl⟩
  · intro x
    simpa only [mem_univ,forall_const] using (he x).symm.trans (eq x)

end Lower

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- The unrestricted minimum for the full diagonal, including empty
alphabets. The upper bound uses just one cut. -/
theorem diagonal_rank (K D : Type) [Field K] [Fintype D] (b : ι) :
    IsLeast (counts (A := fun _ : ι => D)
      (fun x => if ∀ i, x i = x b then (1 : K) else 0)) (Fintype.card D) := by
  obtain ⟨c,hc⟩ := exists_ne b
  constructor
  · refine ⟨D,inferInstance,fun _ => {b},?_,rfl⟩
    refine ⟨fun _ => ⟨⟨b,mem_univ _,by simp⟩,⟨c,mem_univ _,by simpa⟩⟩,
      fun z x => if x b = z then 1 else 0,
      fun z x => if ∀ i, i ≠ b → x i = z then 1 else 0,?_,?_,?_⟩
    · intro z x y h
      simp only [h b (mem_singleton_self _)]
    · intro z x y h
      have read (i) (e : i ≠ b) : x i = y i := h i (by simp [e])
      exact if_congr ⟨fun hx i e => (read i e).symm.trans (hx i e),
        fun hy i e => (read i e).trans (hy i e)⟩ rfl rfl
    · intro x
      rw [Fintype.sum_eq_single (x b)]
      · have iff : (∀ i, x i = x b) ↔ ∀ i, i ≠ b → x i = x b := by
          exact ⟨fun h i _ => h i,fun h i => if e : i = b then congrArg x e else h i e⟩
        simp [iff]
      · intro z hz
        simp [Ne.symm hz]
  · rintro r ⟨J,_,L,h,rfl⟩
    exact diagonal_lower b (fun _ => id) (fun _ => rfl) h

#print axioms diagonal_lower
#print axioms diagonal_rank
end ATG.Partition
