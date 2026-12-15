import PartitionBase

/-! Active coordinates during diagonal elimination. Orient each term
towards the site being removed. A surviving product loses just that
site on the left and keeps the entire right side. -/
noncomputable section
namespace ATG.Partition
open Finset
open scoped Classical

variable {ι K D : Type} [DecidableEq ι] [Field K] {s : Finset ι}

def Split (s : Finset ι) (X : (ι → D) → K) : Prop :=
  ∃ (L R : Finset ι) (f g : (ι → D) → K),
    (L.Nonempty ∧ R.Nonempty ∧ Disjoint L R ∧ L ∪ R = s) ∧
    Reads (A := fun _ => D) L f ∧ Reads (A := fun _ => D) R g ∧
    ∀ x, X x = f x * g x

theorem Split.orient {X : (ι → D) → K} (h : Split s X) {a : ι} (ha : a ∈ s) :
    ∃ (L R : Finset ι) (f g : (ι → D) → K),
      (a ∈ L ∧ R.Nonempty ∧ Disjoint L R ∧ L ∪ R = s) ∧
      Reads (A := fun _ => D) L f ∧ Reads (A := fun _ => D) R g ∧
      ∀ x, X x = f x * g x := by
  obtain ⟨L,R,f,g,⟨hl,hr,dis,rfl⟩,hf,hg,eq⟩ := h
  rcases mem_union.mp ha with hL | hR
  · exact ⟨L,R,f,g,⟨hL,hr,dis,rfl⟩,hf,hg,eq⟩
  · exact ⟨R,L,g,f,⟨hR,hl,dis.symm,union_comm _ _⟩,hg,hf,fun x => (eq x).trans (mul_comm _ _)⟩

variable [Fintype D] {a b : ι} {U : Finset D}

/-- Set the pivot to the summation variable and restrict every other
letter to the untouched subset. -/
def plug (a : ι) (x : ι → ↥U) (z : D) : ι → D :=
  fun i => if i = a then z else (x i).val

def contract (a : ι) (U : Finset D) (v : D → K) (X : (ι → D) → K) (x : ι → ↥U) : K :=
  ∑ z, v z * X (plug a x z)

variable {X f g : (ι → D) → K} {L R : Finset ι} {v : D → K}

private theorem separate (ha : a ∈ L) (hd : Disjoint L R)
    (hg : Reads (A := fun _ => D) R g) (eq : ∀ x, X x = f x * g x) (x : ι → ↥U) :
    contract a U v X x = contract a U v f x * g (fun i => (x i).val) := by
  rw [contract,contract,sum_mul]
  apply sum_congr rfl
  intro z _
  have same : g (plug a x z) = g (fun i => (x i).val) := by
    apply hg
    intro i hi
    exact if_neg (show i ≠ a from fun e => disjoint_left.mp hd ha (e ▸ hi))
  rw [eq,same,mul_assoc]

theorem contract_zero (ha : a ∈ L) (hd : Disjoint L R)
    (hf : Reads (A := fun _ => D) L f) (hg : Reads (A := fun _ => D) R g)
    (eq : ∀ x, X x = f x * g x) (single : L.erase a = ∅)
    (zero : ∑ z, v z * f (fun _ => z) = 0) (x : ι → ↥U) :
    contract a U v X x = 0 := by
  have same (z : D) : f (plug a x z) = f (fun _ => z) := by
    apply hf
    intro i hi
    have e : i = a := by
      by_contra ne
      have h := mem_erase.mpr ⟨ne,hi⟩
      simp [single] at h
    exact if_pos e
  rw [separate ha hd hg eq,contract]
  simp only [same,zero,zero_mul]

theorem contract_split (ha : a ∈ L) (hr : R.Nonempty) (hd : Disjoint L R) (hs : L ∪ R = s)
    (hf : Reads (A := fun _ => D) L f) (hg : Reads (A := fun _ => D) R g)
    (eq : ∀ x, X x = f x * g x) (survive : L.erase a ≠ ∅) :
    Split (s.erase a) (contract a U v X) := by
  refine ⟨L.erase a,R,contract a U v f,fun x => g (fun i => (x i).val),
    ⟨nonempty_iff_ne_empty.mpr survive,hr,hd.mono_left (erase_subset _ _),?_⟩,
    ?_,?_,separate ha hd hg eq⟩
  · rw [← hs,erase_union_distrib,erase_eq_of_not_mem (disjoint_left.mp hd ha)]
  · intro x y h
    apply sum_congr rfl
    intro z _
    apply congrArg (v z * ·)
    apply hf
    intro i hi
    by_cases e : i = a
    · simp [plug,e]
    · simp [plug,e,h i (mem_erase.mpr ⟨e,hi⟩)]
  · intro x y h
    exact hg _ _ fun i hi => congrArg Subtype.val (h i hi)

/-- No rescaling is needed on U, even over a finite field. -/
theorem contract_diagonal (ha : a ∈ s) (ne : b ≠ a) (hv : ∀ z ∈ U, v z = 1)
    (x : ι → ↥U) :
    contract a U v (fun y => if ∀ i ∈ s, y i = y b then 1 else 0) x =
      if ∀ i ∈ s.erase a, x i = x b then 1 else 0 := by
  have test (z : D) : (∀ i ∈ s, plug a x z i = plug a x z b) ↔
      z = (x b).val ∧ ∀ i ∈ s.erase a, x i = x b := by
    constructor
    · intro h
      refine ⟨by simpa [plug,ne] using h a ha,?_⟩
      intro i hi
      obtain ⟨e,hi⟩ := mem_erase.mp hi
      exact Subtype.ext (by simpa [plug,e,ne] using h i hi)
    · rintro ⟨rfl,h⟩ i hi
      by_cases e : i = a
      · simp [plug,e,ne]
      · simp [plug,e,ne,h i (mem_erase.mpr ⟨e,hi⟩)]
  rw [contract,Fintype.sum_eq_single (x b).val]
  · simp [test,hv _ (x b).property]
  · intro z hz
    simp [test,hz]

#print axioms contract_zero
#print axioms contract_split
#print axioms contract_diagonal
end ATG.Partition
