import GeoCut
import ModExact

/-! Forgetting readers of a shared label is an exact local restriction.
At least one reader must remain to pin its value, so the sum over the
forgotten readings contributes no multiplicity. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- Restrict each label to a nonempty subfamily of its original readers.
The alphabets and the number of copies are unchanged. -/
theorem labels_subset_maps {T S : I → Finset ι} (d : I → ℕ)
    (sub : ∀ p, T p ⊆ S p) (keep : ∀ p, (T p).Nonempty) :
    ∃ f : Maps (labels T d).axis (labels S d).axis Unit,
      Bounded 0 f ∧ run f (labels S d).entries = (labels T d).entries := by
  classical
  choose a ha using keep
  let read (i : ι) (y : Readings S d i) : Readings T d i :=
    fun p h => y p (sub p h)
  let f : Maps (Readings T d) (Readings S d) Unit :=
    fun i _ x y => if x = read i y then 1 else 0
  have hf : Bounded 0 f := by
    intro i j x y
    unfold f
    split
    · exact Height.one _
    · exact Height.zero _
  refine ⟨f,hf,?_⟩
  funext x
  let fill : Key (labels S d).axis := fun _ p _ => x (a p) p (ha p)
  have good : Agree S d fill := fun _ _ _ _ _ => rfl
  have vanishes (y : Key (Readings S d)) (ne : ¬ ∀ i, x i = read i (y i)) :
      (∏ i, f i () (x i) (y i)) = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp ne
    exact prod_eq_zero (mem_univ i) (if_neg hi)
  unfold run
  rw [Fintype.sum_unique,sum_eq_single fill]
  · change (∏ i, f i () (x i) (fill i)) * (if Agree S d fill then 1 else 0) =
      if Agree T d x then 1 else 0
    rw [if_pos good,mul_one]
    by_cases ok : Agree T d x
    · rw [if_pos ok]
      refine prod_eq_one fun i _ => if_pos ?_
      exact funext fun p => funext fun h => ok p i (a p) h (ha p)
    · rw [if_neg ok]
      apply vanishes
      intro all
      apply ok
      intro p i j hi hj
      rw [all i, all j]
  · intro y _ ne
    change (∏ i, f i () (x i) (y i)) * (if Agree S d y then 1 else 0) = 0
    by_cases ok : Agree S d y
    · rw [vanishes y _,zero_mul]
      intro all
      apply ne
      funext i p h
      change y i p h = x (a p) p (ha p)
      rw [all (a p)]
      exact ok p i (a p) h (sub p (ha p))
    · rw [if_neg ok,mul_zero]
  · simp

theorem labels_subset_le {T S : I → Finset ι} (d : I → ℕ)
    (sub : ∀ p, T p ⊆ S p) (keep : ∀ p, (T p).Nonempty) :
    labels T d ≤ labels S d := by
  obtain ⟨f,hf,eq⟩ := labels_subset_maps d sub keep
  exact Rel.of_exact (labels T d).dyadic (labels S d).dyadic hf eq

/-- A pair of designated endpoints can coincide, in which case one
reader remains and the restricted label has singleton support. -/
theorem endpoints_le (S : I → Finset ι) (t : I → ℕ) (a b : I → ι)
    (ha : ∀ i, a i ∈ S i) (hb : ∀ i, b i ∈ S i) :
    target (fun i => {a i,b i}) t ≤ target S t := by
  apply labels_subset_le
  · intro p i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ha p
    · exact hb p
  · exact fun i => ⟨a i,mem_insert_self _ _⟩

#print axioms labels_subset_maps
#print axioms labels_subset_le
#print axioms endpoints_le
end ATG.Geo
