import PartitionMixed

/-! The minimum number of bounded partition terms in an approximation.
On finite axes, exact expansion along one axis always provides a witness
even at height zero. -/
noncomputable section
namespace ATG.Partition
open ATG.ModOrder Finset
open scoped Classical

variable {A : Fin 4 → Type} {X Y : Tensor A} {h q : ℕ}

def mixedCounts (X : Tensor A) (h q : ℕ) : Set ℕ :=
  {r | ∃ (J : Type) (_ : Fintype J) (L : J → Finset (Fin 4)) (Y : Tensor A),
    BoundedPartition Y L h ∧ Accuracy q X Y ∧ Fintype.card J = r}

def mixedRank (X : Tensor A) (h q : ℕ) : ℕ := sInf (mixedCounts X h q)

theorem mixedRank_le {J : Type} [Fintype J] {L : J → Finset (Fin 4)}
    (dec : BoundedPartition Y L h) (acc : Accuracy q X Y) :
    mixedRank X h q ≤ Fintype.card J :=
  Nat.sInf_le (s := mixedCounts X h q) ⟨J,inferInstance,L,Y,dec,acc,rfl⟩

theorem mixedRank_least [∀ i, Fintype (A i)] (X : Tensor A) (h q : ℕ) :
    IsLeast (mixedCounts X h q) (mixedRank X h q) := by
  refine ⟨Nat.sInf_mem ?_,fun _ hr => Nat.sInf_le hr⟩
  refine ⟨_,A 0,inferInstance,fun _ => {0},X,?_,fun _ => ⟨0,0,High.zero _,Low.zero _,by simp⟩,rfl⟩
  refine ⟨fun _ => (show ({0} : Finset (Fin 4)) ∈ cuts by decide),fun a x => if x 0 = a then 1 else 0,
    fun a x => X (Function.update x 0 a),?_,?_,?_,?_⟩
  · intro a x y same
    simp only [same 0 (mem_singleton_self _)]
  · intro a x y same
    apply congrArg X
    funext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [hi,same i (by simp [hi])]
  · intro a x
    dsimp only
    split
    · exact Height.one _
    · exact Height.zero _
  · intro x
    simp

/-- Any actual mixed partition of minimum size is subject to the
diagonal test. No assumption on the heights of the opposite factors. -/
theorem mixedRank_lower [∀ i, Fintype (A i)] {D : Type} [Fintype D] {p : ℕ}
    (e : ∀ i, D → A i) (diag : ∀ x : Fin 4 → D,
      X (fun i => e i (x i)) = if ∀ i, x i = x 3 then 1 else 0)
    (h : ℕ) (size : Fintype.card D ≤ 2^p) (tiny : 4*p < q) :
    Fintype.card D ≤ mixedRank X h q * (2*h + 3*p + 1) := by
  obtain ⟨J,_,L,Y,dec,acc,card⟩ := (mixedRank_least X h q).1
  rw [← card]
  exact mixed_diagonal_lower e diag dec acc size tiny

theorem mixedRank_select [∀ i, Fintype (A i)] {B : Fin 4 → Type} (X : Tensor A)
    (e : ∀ i, B i → A i) (h q : ℕ) :
    mixedRank (fun x : Key B => X (fun i => e i (x i))) h q ≤ mixedRank X h q := by
  obtain ⟨J,_,L,Y,dec,acc,card⟩ := (mixedRank_least X h q).1
  rw [← card]
  exact mixedRank_le (dec.select e) (fun x => acc (fun i => e i (x i)))

#print axioms mixedRank_le
#print axioms mixedRank_least
#print axioms mixedRank_lower
#print axioms mixedRank_select
end ATG.Partition
