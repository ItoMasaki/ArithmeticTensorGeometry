import GeoThreeTarget
import PartitionFour

/-! A choice of directions for pricing the words of a supply.
Each positive cut may be replaced by a singleton or one fixed balanced
cut if neither the missing demand bits nor any branch cost increases. -/
namespace ATG.Geo.Cuts
open ATG.Partition Finset
open scoped Classical

variable {I A : Type} [Fintype A] {P : Cuts (Fin 4)}

def FourChoice (P : Cuts (Fin 4)) (T : A → Finset (Fin 4)) (t : A → ℕ)
    (S : I → Finset (Fin 4)) (x : I → ℕ) : Prop :=
  ∃ L : Finset (Fin 4), L.card = 2 ∧ ∀ M : Finset (Fin 4), 0 < P.w M →
    ∃ N : Finset (Fin 4), N ∈ cuts ∧ (N = L ∨ ∃ i, N = {i}) ∧
      missing N T t ≤ missing M T t ∧
      ∀ i, (if Cross N (S i) then x i else 0) ≤ (if Cross M (S i) then x i else 0)

/-- At most one balanced cut has positive weight, up to complement.
There are no restrictions on weights in singleton directions. -/
def OneBalanced (P : Cuts (Fin 4)) : Prop :=
  ∃ L : Finset (Fin 4), L.card = 2 ∧ 0 ∈ L ∧
    ∀ M : Finset (Fin 4), 0 < P.w M → M.card = 2 → M = L ∨ Mᶜ = L

theorem choice_of_balanced (P : Cuts (Fin 4)) (T : A → Finset (Fin 4))
    (t : A → ℕ) (S : I → Finset (Fin 4)) (x : I → ℕ) (L : Finset (Fin 4))
    (two : L.card = 2) (left : 0 ∈ L)
    (cheaper : ∀ M : Finset (Fin 4), 0 < P.w M → M.card = 2 →
      missing L T t ≤ missing M T t ∧
      ∀ i, (if Cross L (S i) then x i else 0) ≤ (if Cross M (S i) then x i else 0)) :
    P.FourChoice T t S x := by
  refine ⟨L,two,fun M pos => ?_⟩
  by_cases balanced : M.card = 2
  · exact ⟨L,(mem_cuts_iff _).mpr (.inr ⟨two,left⟩),.inl rfl,cheaper M pos balanced⟩
  rcases (classify M).mp (P.full_cross pos rfl) with mem | mem
  · have one := ((mem_cuts_iff _).mp mem).resolve_right (fun h => balanced h.1)
    exact ⟨M,mem,.inr (card_eq_one.mp one),le_rfl,fun _ => le_rfl⟩
  · have one : Mᶜ.card = 1 := by
      rcases (mem_cuts_iff _).mp mem with h|⟨h,_⟩
      · exact h
      rw [card_compl,Fintype.card_fin] at h
      omega
    refine ⟨Mᶜ,mem,.inr (card_eq_one.mp one),?_⟩
    simp [missing,cross_compl]

theorem OneBalanced.choice (one : P.OneBalanced) (T : A → Finset (Fin 4)) (t : A → ℕ)
    (S : I → Finset (Fin 4)) (x : I → ℕ) : P.FourChoice T t S x := by
  obtain ⟨L,two,left,h⟩ := one
  apply choice_of_balanced P T t S x L two left
  intro M pos balanced
  rcases h M pos balanced with eq|eq <;> simp [← eq,missing,cross_compl]

/-- All balanced cuts split exactly the supports of size at least three
among the active branches. Take one minimizing the missing demand bits. -/
theorem choice_of_no_pair (P : Cuts (Fin 4)) (T : A → Finset (Fin 4)) (t : A → ℕ)
    {S : I → Finset (Fin 4)} {x : I → ℕ} (no : ∀ i, x i ≠ 0 → (S i).card ≠ 2) :
    P.FourChoice T t S x := by
  let B := cuts.filter fun L => L.card = 2
  have ne : B.Nonempty := ⟨{0,1},by decide⟩
  obtain ⟨L,hl,min⟩ := exists_min_image B (fun L => missing L T t) ne
  obtain ⟨mem,two⟩ := mem_filter.mp hl
  have left := (((mem_cuts_iff _).mp mem).resolve_left (by omega)).2
  apply choice_of_balanced P T t S x L two left
  intro M pos tm
  constructor
  · rcases (classify M).mp (P.full_cross pos rfl) with hm|hm
    · exact min _ (mem_filter.mpr ⟨hm,tm⟩)
    have tc : Mᶜ.card = 2 := by rw [card_compl,Fintype.card_fin,tm]
    simpa only [missing,cross_compl] using min _ (mem_filter.mpr ⟨hm,tc⟩)
  intro i
  by_cases zero : x i = 0
  · simp [zero]
  have same (N U : Finset (Fin 4)) (hn : N.card = 2) (hu : U.card ≠ 2) :
      Cross N U ↔ 3 ≤ U.card := by
    constructor
    · rintro ⟨⟨a,ha,an⟩,b,hb,bn⟩
      have one : 1 < U.card := one_lt_card.mpr ⟨a,ha,b,hb,fun h => bn (h ▸ an)⟩
      omega
    intro large
    have hc : Nᶜ.card = 2 := by rw [card_compl,Fintype.card_fin,hn]
    obtain ⟨a,ha,na⟩ := not_subset.mp (show ¬ U ⊆ Nᶜ from
      fun h => by have := card_le_card h; omega)
    exact ⟨⟨a,ha,by simpa using na⟩,not_subset.mp (fun h => by have := card_le_card h; omega)⟩
  rw [same L _ two (no i zero),same M _ tm (no i zero)]

#print axioms choice_of_balanced
#print axioms OneBalanced.choice
#print axioms choice_of_no_pair
end ATG.Geo.Cuts
