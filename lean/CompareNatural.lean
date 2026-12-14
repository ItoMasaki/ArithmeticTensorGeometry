import CompareLaws
import Mathlib.Data.Matrix.Rank

/-! The restriction order on diagonal tensors reflects their size over
any field. Separate one site from the others. The selected coordinates
give an identity matrix factoring through the supply alphabet. -/
namespace ATG.Ordinary
open ATG.ModOrder Matrix Finset

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

private theorem diagonal_test (n : ℕ)
    (f : ∀ i, ((1 : Raw ι K).copies (Fin n)).axis i → K) :
    ((1 : Raw ι K).copies (Fin n)).test f = ∑ k : Fin n, ∏ i, f i (k,()) := by
  rw [Raw.test_copies]
  refine sum_congr rfl fun k _ => ?_
  change (∑ x : ι → Unit, (1 : K) * ∏ i, f i (k,x i)) = _
  rw [Fintype.sum_unique,one_mul]

variable [Nontrivial ι]

private theorem diagonal_entry (i₀ : ι) {m : ℕ} (u v : Fin m) :
    ((1 : Raw ι K).copies (Fin m)).entry
      (fun i => (if i = i₀ then u else v,())) = if u = v then 1 else 0 := by
  letI : ∀ i, DecidableEq (((1 : Raw ι K).copies (Fin m)).axis i) :=
    fun _ => inferInstanceAs (DecidableEq (Fin m × Unit))
  rw [← Raw.test_delta,diagonal_test,sum_eq_single u]
  · by_cases h : u = v
    · subst v
      simp
    · obtain ⟨j,hj⟩ := exists_ne i₀
      rw [if_neg h]
      apply prod_eq_zero (mem_univ j)
      apply if_neg
      rw [if_neg hj]
      exact fun e => Ne.symm h (congrArg Prod.fst e)
  · intro k _ ne
    apply prod_eq_zero (mem_univ i₀)
    apply if_neg
    rw [if_pos rfl]
    exact fun e => ne.symm (congrArg Prod.fst e)
  · simp

private theorem diagonal_order {m n : ℕ}
    (h : ((1 : Raw ι K).copies (Fin m)).Res ((1 : Raw ι K).copies (Fin n))) : m ≤ n := by
  obtain ⟨F,eq⟩ := h
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  let f (i : ι) (u : Fin m) (k : Fin n) := F i (u,()) (k,())
  let L : Matrix (Fin m) (Fin n) K := of (f i₀)
  let R : Matrix (Fin n) (Fin m) K := of fun k v => ∏ i ∈ univ.erase i₀, f i v k
  have fac : (1 : Matrix (Fin m) (Fin m) K) = L * R := by
    ext u v
    rw [Matrix.one_apply,← diagonal_entry i₀ u v,eq,diagonal_test,Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_prod_erase _ _ (mem_univ i₀)]
    simp only [ite_true,eq_self,of_apply,L,R]
    refine congrArg (f i₀ u k * ·) ?_
    refine prod_congr rfl fun i hi => ?_
    rw [if_neg (mem_erase.mp hi).1]
  have le := (rank_mul_le_left L R).trans (rank_le_card_width L)
  rwa [← fac,rank_one,Fintype.card_fin,Fintype.card_fin] at le

theorem nat_order (m n : ℕ) (h : (m : Classes ι K) ≤ n) : m ≤ n := by
  apply diagonal_order (ι := ι) (K := K)
  rw [← cls_le,cls_copies,cls_copies,cls_one,mul_one,mul_one,
    Fintype.card_fin,Fintype.card_fin]
  exact h

#print axioms nat_order
end ATG.Ordinary
