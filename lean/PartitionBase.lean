import GeoCut

/-! Partition rank with a separate proper cut for each summand.
Both factors use full keys, with locality specifying which coordinates
they can read. Repeated cuts, zero terms and empty sums are allowed. -/
noncomputable section
namespace ATG.Partition
open ATG.ModOrder ATG.Geo Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    {K J : Type} [Field K] [Fintype J]

def Reads (L : Finset ι) (f : Key A → K) : Prop :=
  ∀ x y, (∀ i ∈ L, x i = y i) → f x = f y

def HasPartition (X : Key A → K) (L : J → Finset ι) : Prop :=
  (∀ j, Cross (L j) univ) ∧
  ∃ f g : J → Key A → K, (∀ j, Reads (L j) (f j)) ∧ (∀ j, Reads (L j)ᶜ (g j)) ∧
    ∀ x, X x = ∑ j, f j x * g j x

def counts (X : Key A → K) : Set ℕ :=
  {r | ∃ (J : Type) (_ : Fintype J) (L : J → Finset ι),
    HasPartition X L ∧ Fintype.card J = r}

theorem HasPartition.select {X : Key A → K} {L : J → Finset ι} (h : HasPartition X L)
    (e : ∀ i, B i → A i) :
    HasPartition (fun x : Key B => X (fun i => e i (x i))) L := by
  obtain ⟨hc,f,g,hf,hg,eq⟩ := h
  let lift (x : Key B) : Key A := fun i => e i (x i)
  exact ⟨hc,fun j => f j ∘ lift, fun j => g j ∘ lift,
    fun j x y hxy => hf j _ _ fun i hi => congrArg (e i) (hxy i hi),
    fun j x y hxy => hg j _ _ fun i hi => congrArg (e i) (hxy i hi),
    fun x => eq (lift x)⟩

/-- A fixed-cut decomposition may use arbitrary factors on each side.
There are no height or positivity conditions on them. -/
theorem fixed_iff {X : Key A → K} {L : Finset ι} (hc : Cross L univ) :
    HasPartition X (fun _ : J => L) ↔
    ∃ f g : J → Key A → K, ∀ x y, X (mix L x y) = ∑ j, f j x * g j y := by
  constructor
  · rintro ⟨_,f,g,hf,hg,eq⟩
    refine ⟨f,g,fun x y => (eq _).trans (sum_congr rfl fun j _ => ?_)⟩
    exact congrArg₂ (· * ·) (hf j _ x fun i hi => if_pos hi)
      (hg j _ y fun i hi => if_neg (mem_compl.mp hi))
  · rintro ⟨f,g,eq⟩
    by_cases h : Nonempty (Key A)
    · obtain ⟨z⟩ := h
      refine ⟨fun _ => hc,fun j x => f j (mix L x z),fun j y => g j (mix L z y),?_,?_,?_⟩
      · intro j x y hxy
        apply congrArg (f j)
        funext i
        by_cases hi : i ∈ L <;> simp [mix,hi,hxy]
      · intro j x y hxy
        apply congrArg (g j)
        funext i
        by_cases hi : i ∈ L
        · simp [mix,hi]
        · simp [mix,hi,hxy i (mem_compl.mpr hi)]
      · intro x
        have e : mix L (mix L x z) (mix L z x) = x := by
          funext i
          by_cases hi : i ∈ L <;> simp [mix,hi]
        exact (congrArg X e.symm).trans (eq _ _)
    · exact ⟨fun _ => hc, f, g, fun _ x => (h ⟨x⟩).elim, fun _ x => (h ⟨x⟩).elim,
        fun x => (h ⟨x⟩).elim⟩

#print axioms HasPartition.select
#print axioms fixed_iff
end ATG.Partition
