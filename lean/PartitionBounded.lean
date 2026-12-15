import PartitionFour

/-! A height constraint on the canonical side of each term. This is
the isolated site of a singleton cut, or the side containing site zero
of a balanced cut. The opposite factor may have arbitrary coefficients. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Geo Finset

variable {A B : Fin 4 → Type} {J : Type} [Fintype J] {L : J → Finset (Fin 4)}
    {Y : Tensor A} {h : ℕ}

def BoundedPartition (Y : Tensor A) (L : J → Finset (Fin 4)) (h : ℕ) : Prop :=
  (∀ j, L j ∈ cuts) ∧
  ∃ f g : J → Key A → ℚ, (∀ j, Reads (L j) (f j)) ∧ (∀ j, Reads (L j)ᶜ (g j)) ∧
    (∀ j x, Height h (f j x)) ∧ ∀ x, Y x = ∑ j, f j x * g j x

theorem BoundedPartition.forget (dec : BoundedPartition Y L h) : HasPartition Y L := by
  obtain ⟨hc,f,g,hf,hg,_,eq⟩ := dec
  exact ⟨fun j => (classify _).mpr (.inl (hc j)),f,g,hf,hg,eq⟩

theorem BoundedPartition.select (dec : BoundedPartition Y L h) (e : ∀ i, B i → A i) :
    BoundedPartition (fun x : Key B => Y (fun i => e i (x i))) L h := by
  obtain ⟨hc,f,g,hf,hg,ht,eq⟩ := dec
  let lift (x : Key B) : Key A := fun i => e i (x i)
  exact ⟨hc,fun j => f j ∘ lift, fun j => g j ∘ lift,
    fun j x y hxy => hf j _ _ fun i hi => congrArg (e i) (hxy i hi),
    fun j x y hxy => hg j _ _ fun i hi => congrArg (e i) (hxy i hi),
    fun j x => ht j (lift x),fun x => eq (lift x)⟩

/-- For two-sided height bounds no orientation has to be chosen in advance. -/
theorem bounded_of_both (proper : ∀ j, Cross (L j) univ) (f g : J → Key A → ℚ)
    (hf : ∀ j, Reads (L j) (f j)) (hg : ∀ j, Reads (L j)ᶜ (g j))
    (bf : ∀ j x, Height h (f j x)) (bg : ∀ j x, Height h (g j x))
    (eq : ∀ x, Y x = ∑ j, f j x * g j x) :
    ∃ P : J → Finset (Fin 4), BoundedPartition Y P h := by
  let side j := if L j ∈ cuts then L j else (L j)ᶜ
  refine ⟨side,?_,fun j => if L j ∈ cuts then f j else g j,
    fun j => if L j ∈ cuts then g j else f j,?_,?_,?_,?_⟩
  · intro j
    unfold side
    split
    · assumption
    · exact ((classify _).mp (proper j)).resolve_left (by assumption)
  · intro j
    by_cases e : L j ∈ cuts
    · simpa [side,e] using hf j
    · simpa [side,e] using hg j
  · intro j
    by_cases e : L j ∈ cuts
    · simpa [side,e] using hg j
    · simpa [side,e] using hf j
  · intro j x
    dsimp only
    split
    · exact bf j x
    · exact bg j x
  · intro x
    refine (eq x).trans (sum_congr rfl fun j _ => ?_)
    by_cases e : L j ∈ cuts <;> simp [e,mul_comm]

#print axioms BoundedPartition.forget
#print axioms BoundedPartition.select
#print axioms bounded_of_both
end ATG.Partition
