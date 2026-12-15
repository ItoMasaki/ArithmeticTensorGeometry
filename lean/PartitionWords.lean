import PartitionBase
import PrecisionLabels

/-! Regroup the copies of each shared label into one longer word.
The relabelling at every site is invertible, preserving all term counts
even for decompositions that mix different cuts. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

omit [Fintype ι] in
theorem target_word_equiv (S : I → Finset ι) (t : I → ℕ) (n : ℕ) :
    ∃ e : ∀ i, Axis (target S t).axis n i ≃ (target S (fun j => t j * n)).axis i,
      ∀ x, (target S (fun j => t j * n)).entries (fun i => e i (x i)) =
        power (target S t).entries n x := by
  let d := fun j => 2 ^ t j
  let b := fun j => 2 ^ (t j * n)
  let encode : ∀ j, (Fin n → Fin (d j)) ≃ Fin (b j) :=
    fun j => Fintype.equivOfCardEq (by simp [Fintype.card_fun,d,b,pow_mul])
  let e : ∀ i, Axis (Readings S d) n i ≃ Readings S b i := fun _ =>
    { toFun := fun u j h => encode j (fun k => u k j h)
      invFun := fun v k j h => (encode j).symm (v j h) k
      left_inv := by intro u; funext k j h; simp
      right_inv := by intro v; funext j h; simp }
  refine ⟨e,fun x => ?_⟩
  let y : Fin n → Key (Readings S d) := fun k i => x i k
  have same : Agree S b (fun i => e i (x i)) ↔ ∀ k, Agree S d (y k) := by
    constructor
    · intro h k j r s hr hs
      exact congrFun ((encode j).injective (h j r s hr hs)) k
    · intro h j r s hr hs
      exact congrArg (encode j) (funext fun k => h k j r s hr hs)
  change (if Agree S b (fun i => e i (x i)) then (1 : ℚ) else 0) =
    ∏ k, if Agree S d (y k) then 1 else 0
  by_cases h : ∀ k, Agree S d (y k)
  · rw [if_pos (same.mpr h)]
    exact (prod_eq_one fun k _ => if_pos (h k)).symm
  · rw [if_neg (mt same.mp h)]
    obtain ⟨k,hk⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ k) (if_neg hk)).symm

theorem target_words (S : I → Finset ι) (t : I → ℕ) (n : ℕ) :
    counts (power (target S t).entries n) = counts (target S (fun j => t j * n)).entries := by
  obtain ⟨e,eq⟩ := target_word_equiv S t n
  apply Set.Subset.antisymm
  · rintro r ⟨J,inst,L,h,rfl⟩
    refine ⟨J,inst,L,?_,rfl⟩
    simpa only [← eq,Equiv.apply_symm_apply] using h.select (fun i => (e i).symm)
  · rintro r ⟨J,inst,L,h,rfl⟩
    refine ⟨J,inst,L,?_,rfl⟩
    simpa only [eq] using h.select (fun i => e i)

#print axioms target_word_equiv
#print axioms target_words
end ATG.Partition
