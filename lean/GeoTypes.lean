import GeoExtension
import Mathlib.Data.Nat.Log

/-! A large family of words with the same price. The selector is included in the
alphabet, so distinct words still represent distinct direct-sum blocks. -/
noncomputable section
namespace ATG.Geo.Cuts
open ATG.Precision Finset Real

variable {A : Type} [DecidableEq A] {n : ℕ}

private def histogram (u : Fin n → A) (a : A) : Fin (n+1) :=
  ⟨Fintype.card {j // u j = a}, Nat.lt_succ_of_le (by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun j => u j = a))⟩

private theorem rearrange {u v : Fin n → A} (h : histogram u = histogram v) :
    ∃ p : Equiv.Perm (Fin n), ∀ j, v (p j) = u j := by
  let e (a : A) : {j // u j = a} ≃ {j // v j = a} :=
    Fintype.equivOfCardEq (congrArg Fin.val (congrFun h a))
  let p := (Equiv.sigmaFiberEquiv u).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv v))
  exact ⟨p,fun j => (e (u j) ⟨j,rfl⟩).property⟩

variable [Fintype A] [Nonempty A]

private theorem heavy (g : A → ℝ) (hg : ∀ a, 0 < g a) (n : ℕ) :
    ∃ (u : Fin n → A) (d : ℕ) (e : Fin (2^d) ↪ (Fin n → A)),
      (∀ z, ∃ p : Equiv.Perm (Fin n), ∀ j, e z (p j) = u j) ∧
      (∑ a, g a)^n ≤ (↑(2*(n+1)^Fintype.card A : ℕ) : ℝ) * ((2:ℝ)^d * ∏ j, g (u j)) := by
  let cost (v : Fin n → A) := ∏ j, g (v j)
  let group (h : A → Fin (n+1)) := {v : Fin n → A // histogram v = h}
  let mass (h : A → Fin (n+1)) := ∑ v : group h, cost v.val
  obtain ⟨h,_,hmax⟩ := univ.exists_max_image mass univ_nonempty
  have total : (∑ a, g a)^n = ∑ v : Fin n → A, cost v := by
    simpa only [prod_const,card_univ,Fintype.card_fin,cost] using
      Fintype.prod_sum (fun (_ : Fin n) (a : A) => g a)
  have bound : (∑ a, g a)^n ≤ (↑((n+1)^Fintype.card A : ℕ) : ℝ) * mass h := by
    rw [total,← Fintype.sum_fiberwise histogram cost]
    have hle : ∑ j, mass j ≤ ∑ _j : A → Fin (n+1), mass h := sum_le_sum hmax
    simpa only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul] using hle
  have pos : 0 < mass h := by
    by_contra! he
    have z := mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg ((n+1)^Fintype.card A) : (0:ℝ) ≤ _) he
    exact (not_lt_of_ge (bound.trans z)) (pow_pos (sum_pos (fun a _ => hg a) univ_nonempty) _)
  have ne : Nonempty (group h) := by
    by_contra empty
    letI : IsEmpty (group h) := not_nonempty_iff.mp empty
    exact pos.ne' (by simp [mass])
  obtain ⟨u⟩ := ne
  have perm (v : group h) : ∃ p : Equiv.Perm (Fin n), ∀ j, v.val (p j) = u.val j :=
    rearrange (u.property.trans v.property.symm)
  have eq : mass h = Fintype.card (group h) * cost u.val := by
    have same (v : group h) : cost v.val = cost u.val := by
      obtain ⟨p,hp⟩ := perm v
      unfold cost
      rw [← Equiv.prod_comp p (fun j => g (v.val j))]
      simp only [hp]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_congr (s₁ := univ) rfl (fun v _ => same v) :
        mass h = ∑ _ : group h, cost u.val)
  let d := Nat.log 2 (Fintype.card (group h))
  have nz : Fintype.card (group h) ≠ 0 := (Fintype.card_pos_iff.mpr ⟨u⟩).ne'
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^d)) ≤ Fintype.card (group h) by
      rw [Fintype.card_fin]; exact Nat.pow_log_le_self _ nz)
  refine ⟨u.val,d,⟨fun z => (pick z).val,Subtype.val_injective.comp pick.injective⟩,
    fun z => perm (pick z),bound.trans ?_⟩
  have upper : (Fintype.card (group h) : ℝ) ≤ 2 * (2:ℝ)^d := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card (group h))
    rw [pow_succ',show Nat.log 2 (Fintype.card (group h)) = d from rfl] at hlt
    exact_mod_cast hlt.le
  rw [eq,Nat.cast_mul,Nat.cast_ofNat]
  have pos' : 0 ≤ cost u.val := (prod_pos (fun j _ => hg (u.val j))).le
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right upper pos')
    (Nat.cast_nonneg _))
  unfold cost
  exact le_of_eq (by ring)

variable {ι I : Type} [Fintype ι] [Fintype I] [DecidableEq I] [Nonempty I]

theorem dominant (P : Cuts ι) (hp : 0 < width P.w univ)
    (S : I → Finset ι) (x : I → ℕ) (k n : ℕ) :
    ∃ (w : Fin n → I) (d : ℕ) (e : Fin (2^d) ↪ (Fin n → Fin (2^k) × I)),
      (∀ z, ∃ p : Equiv.Perm (Fin n), ∀ j, (e z (p j)).2 = w j) ∧
      ((2:ℝ)^(P.quoteSupply S x k / width P.w univ))^n ≤
        (↑(2*(n+1)^Fintype.card (Fin (2^k) × I) : ℕ) : ℝ) *
          (2:ℝ)^((d:ℝ) + (∑ j, (x (w j):ℝ) * width P.w (S (w j))) / width P.w univ) := by
  let δ := width P.w univ
  let a (i : I) := (x i : ℝ) * width P.w (S i) / δ
  let g (z : Fin (2^k) × I) := (2:ℝ)^(a z.2)
  have h2 : (0:ℝ) < 2 := by norm_num
  have hg (z) : 0 < g z := rpow_pos_of_pos h2 _
  obtain ⟨u,d,e,perm,bound⟩ := heavy g hg n
  let w := fun j => (u j).2
  refine ⟨w,d,e,?_,?_⟩
  · intro z
    obtain ⟨p,hp⟩ := perm z
    exact ⟨p,fun j => congrArg Prod.snd (hp j)⟩
  · have total : (2:ℝ)^(P.quoteSupply S x k / δ) = ∑ z, g z := by
      let B := ∑ i, (2:ℝ)^(a i)
      have hB : 0 < B := sum_pos (fun _ _ => rpow_pos_of_pos h2 _) univ_nonempty
      have logB : (2:ℝ) ^ (log B / log 2) = B := by
        rw [rpow_def_of_pos h2,mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne',
          exp_log hB]
      have he : P.quoteSupply S x k / δ = k + log B / log 2 := by
        rw [quoteSupply,sumPrice,if_neg hp.ne']
        change (δ * (log B / log 2) + (k:ℝ) * δ) / δ = _
        rw [add_div,mul_div_cancel_right₀ _ hp.ne',mul_div_cancel_left₀ _ hp.ne',add_comm]
      rw [he,rpow_add h2,logB,Fintype.sum_prod_type]
      simp only [g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
        Nat.cast_ofNat,rpow_natCast]
      rfl
    rw [total,rpow_add h2,rpow_natCast,sum_div,rpow_sum_of_pos h2]
    exact bound

#print axioms dominant
end ATG.Geo.Cuts
