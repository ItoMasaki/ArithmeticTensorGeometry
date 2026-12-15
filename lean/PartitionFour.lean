import PartitionBase
import PartitionCuts

/-! The seven representatives suffice even when cuts vary term by term.
The same seven tests determine the minimum number of crossing bits. -/
noncomputable section
namespace ATG.Partition
open ATG.ModOrder ATG.Geo Finset
open scoped Classical

variable {K : Type} [Field K] {A : Fin 4 → Type}

theorem seven_cuts (X : Key A → K) (r : ℕ) :
    r ∈ counts X ↔ ∃ (J : Type) (_ : Fintype J) (L : J → Finset (Fin 4)),
      (∀ j, L j ∈ cuts) ∧ HasPartition X L ∧ Fintype.card J = r := by
  constructor
  · rintro ⟨J,inst,L,⟨hc,f,g,hf,hg,eq⟩,rfl⟩
    let side j := if L j ∈ cuts then L j else (L j)ᶜ
    have mem (j) : side j ∈ cuts := by
      unfold side
      split
      · assumption
      · exact ((classify _).mp (hc j)).resolve_left (by assumption)
    refine ⟨J,inst,side,mem,⟨fun j => (classify _).mpr (.inl (mem j)),
      fun j => if L j ∈ cuts then f j else g j,
      fun j => if L j ∈ cuts then g j else f j,?_,?_,?_⟩,rfl⟩
    · intro j
      by_cases h : L j ∈ cuts
      · simpa [side,h] using hf j
      · simpa [side,h] using hg j
    · intro j
      by_cases h : L j ∈ cuts
      · simpa [side,h] using hg j
      · simpa [side,h] using hf j
    · intro x
      refine (eq x).trans (sum_congr rfl fun j _ => ?_)
      by_cases h : L j ∈ cuts <;> simp [h,mul_comm]
  · rintro ⟨J,inst,L,_,h,hr⟩
    exact ⟨J,inst,L,h,hr⟩

variable {I : Type} [Fintype I] (S : I → Finset (Fin 4)) (t : I → ℕ)

def cutBits (L : Finset (Fin 4)) : ℕ :=
  ∑ j, if Cross L (S j) then t j else 0

def minBits : ℕ := cuts.inf' (by exact ⟨{0},by decide⟩) (cutBits S t)

theorem minBits_attained :
    ∃ L ∈ cuts, minBits S t = cutBits S t L :=
  exists_mem_eq_inf' _ _

theorem minBits_le {L : Finset (Fin 4)} (h : Cross L univ) :
    minBits S t ≤ cutBits S t L := by
  rcases (classify L).mp h with hl | hr
  · exact inf'_le _ hl
  · refine (inf'_le (cutBits S t) hr).trans_eq (sum_congr rfl fun j _ => ?_)
    have iff : Cross Lᶜ (S j) ↔ Cross L (S j) := by
      simp only [Cross,mem_compl,not_not]
      exact and_comm
    simp only [iff]

theorem cutBits_mul (n : ℕ) (L : Finset (Fin 4)) :
    cutBits S (fun j => t j * n) L = cutBits S t L * n := by
  simp [cutBits,sum_mul,ite_mul]

#print axioms seven_cuts
#print axioms minBits_attained
#print axioms minBits_le
#print axioms cutBits_mul
end ATG.Partition
