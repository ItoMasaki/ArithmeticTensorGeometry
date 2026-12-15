import PartitionMixedRank
import PartitionAttain
import PartitionLabels

/-! A packing can be truncated to the available precision. At a given
power we may also regroup all slots before choosing the packing. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {I : Type} {S : I → Finset (Fin 4)} {t d : I → ℕ} {p q n : ℕ}

theorem Packing.truncate {r : ℕ} (pack : Packing S t p) (le : r ≤ p) : Packing S t r := by
  obtain ⟨alloc,cover⟩ := pack
  let shrink (b : Fin p) : Option (Fin r) := if h : b.val < r then some ⟨b.val,h⟩ else none
  refine ⟨fun j a => (alloc j a).bind shrink,?_⟩
  intro b L hL
  obtain ⟨j,hj,a,ha⟩ := cover (Fin.castLE le b) L hL
  exact ⟨j,hj,a,by simp [ha,shrink,b.isLt]⟩

variable [Fintype I] [DecidableEq I]

theorem Packing.mixed_lower (pack : Packing S t p) (h : ℕ) (tiny : 4*p < q) :
    2^p ≤ mixedRank (target S t).entries h q * (2*h + 3*p + 1) := by
  obtain ⟨e,he⟩ := pack.diagonal
  have size : Fintype.card (Fin p → Fin 2) = 2^p := by simp [Fintype.card_fun]
  exact size.ge.trans (mixedRank_lower (X := (target S t).entries) e
    (by intro x; rw [he]; split_ifs <;> rfl) h size.le tiny)

theorem labels_mixed_lower (fit : ∀ j, 2 ^ t j ≤ d j)
    (pack : Packing S t p) (h : ℕ) (tiny : 4*p < q) :
    2^p ≤ mixedRank (labels S d).entries h q * (2*h + 3*p + 1) := by
  obtain ⟨e,eq⟩ := binary_restriction S fit
  have le := mixedRank_select (labels S d).entries e h q
  rw [eq] at le
  exact (pack.mixed_lower h tiny).trans (Nat.mul_le_mul_right _ le)

theorem Packing.mixed_power (pack : Packing S t p) (h : ℕ) (tiny : 4*(p*n) < q) :
    2^(p*n) ≤ mixedRank (power (target S t).entries n) h q * (2*h + 3*(p*n) + 1) := by
  obtain ⟨e,he⟩ := pack.power_diagonal n
  have size : Fintype.card (Fin n → Fin p → Fin 2) = 2^(p*n) := by
    simp [Fintype.card_fun,pow_mul]
  exact size.ge.trans (mixedRank_lower (X := power (target S t).entries n) e
    (by intro x; rw [he]; split_ifs <;> rfl) h size.le tiny)

theorem mixed_repacked (S : I → Finset (Fin 4)) (t : I → ℕ) (n h : ℕ)
    (pack : Packing S (fun j => t j * n) p) (tiny : 4*p < q) :
    2^p ≤ mixedRank (power (target S t).entries n) h q * (2*h + 3*p + 1) := by
  obtain ⟨e,eq⟩ := target_word_equiv S t n
  have le := mixedRank_select (power (target S t).entries n) (fun i => (e i).symm) h q
  simp only [← eq,Equiv.apply_symm_apply] at le
  exact (pack.mixed_lower h tiny).trans (Nat.mul_le_mul_right _ le)

/-- For every four-site family, including empty and repeated supports.
A smaller p can be chosen when the available precision is limited. -/
theorem mixed_target_bounds (S : I → Finset (Fin 4)) (t : I → ℕ) (n h : ℕ)
    (fit : p ≤ (minBits S t * n + 2) / 3) (tiny : 4*p < q) :
    2^p ≤ mixedRank (power (target S t).entries n) h q * (2*h + 3*p + 1) ∧
    mixedRank (power (target S t).entries n) h q ≤ 2^(minBits S t * n) := by
  refine ⟨mixed_repacked S t n h (packing_power_min S t n fit) tiny,?_⟩
  obtain ⟨L,hL,eq⟩ := minBits_attained S t
  obtain ⟨J,_,Y,dec,acc,card⟩ := target_attain S t hL n h q
  rw [eq,← card]
  exact mixedRank_le dec acc

#print axioms Packing.truncate
#print axioms Packing.mixed_lower
#print axioms labels_mixed_lower
#print axioms Packing.mixed_power
#print axioms mixed_repacked
#print axioms mixed_target_bounds
end ATG.Partition
