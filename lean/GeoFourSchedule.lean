import GeoFourNetwork

/-! Encode each batch of identical selector and wire jointly. Rounding
up costs at most one extra slot per batch, independently of the word.
Any unallocated positions can repeat an existing slot. -/
namespace ATG.Geo
open Finset Filter
open scoped Classical

variable {I B : Type} [Fintype B] {n d : ℕ} {bits : B → ℕ}

private theorem schedule_count (room : (∑ b, bits b) < d)
    (large : Fintype.card (Fin 2 × B) * d ≤ n) (w : Fin n → Fin 2) :
    (∑ g : Fin 2 × B, (Fintype.card {j // w j = g.1} * bits g.2 / d + 1)) ≤ n := by
  let m (a : Fin 2) := Fintype.card {j // w j = a}
  have total : ∑ a, m a = n := by
    simpa [m] using Fintype.sum_fiberwise w (fun _ => (1:ℕ))
  apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt room)
  rw [sum_mul]
  calc
    _ ≤ ∑ g : Fin 2 × B, (m g.1 * bits g.2 + d) := by
      refine sum_le_sum fun g _ => ?_
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    _ = n * (∑ b, bits b) + Fintype.card (Fin 2 × B) * d := by
      rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,Fintype.sum_prod_type]
      simp only [← mul_sum,← sum_mul,total]
    _ ≤ n * ((∑ b, bits b) + 1) := by rw [mul_add,mul_one]; exact Nat.add_le_add_left large _
    _ ≤ n * d := Nat.mul_le_mul_left _ room

variable [Nonempty B] {Z : B → Type} [∀ b, Fintype (Z b)]
    {x : I → ℕ} {edge : Fin 2 → B → I}

/-- One schedule exists for every word of every sufficiently large
length, including words in which one selector does not occur. -/
theorem schedule (size : ∀ b, Fintype.card (Z b) ≤ 2^bits b)
    (cap : ∀ a b, x (edge a b) = d) (room : (∑ b, bits b) < d) :
    ∀ᶠ n in Filter.atTop, ∀ w : Fin n → Fin 2, Slots x Z edge w := by
  filter_upwards [eventually_ge_atTop (Fintype.card (Fin 2 × B) * d)] with n large
  intro w
  let count (g : Fin 2 × B) := Fintype.card {j // w j = g.1} * bits g.2 / d + 1
  let D := Σ g, Fin (count g)
  have fit : Fintype.card D ≤ Fintype.card (Fin n) := by
    simpa only [D,Fintype.card_sigma,Fintype.card_fin,count] using schedule_count room large w
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fit
  letI : Nonempty D := ⟨⟨(0,Classical.arbitrary B),⟨0,Nat.succ_pos _⟩⟩⟩
  let slot : Fin n → D := Function.invFun e
  have onto : Function.Surjective slot := Function.invFun_surjective e.injective
  have batch (g : Fin 2 × B) : Nonempty (Batch Z w g ↪
      (Fin (count g) → Fin (2^x (edge g.1 g.2)))) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold Batch
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,cap]
    refine (Nat.pow_le_pow_left (size _) _).trans ?_
    rw [← pow_mul,← pow_mul,mul_comm (bits g.2)]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.lt_mul_div_succ _ (Nat.zero_lt_of_lt room)).le
  let code (g) := Classical.choice (batch g)
  refine ⟨fun j => edge (slot j).1.1 (slot j).1.2,fun j => (slot j).1,
    fun j v => code (slot j).1 v (slot j).2,fun _ => rfl,?_⟩
  intro a v u eq
  apply (code a).injective
  funext k
  have recovers (r : D) : ∀ h : r.1 = a,
      code r.1 (h.symm ▸ v) r.2 = code r.1 (h.symm ▸ u) r.2 := by
    obtain ⟨j,rfl⟩ := onto r
    exact eq j
  exact recovers ⟨a,k⟩ rfl

#print axioms schedule
end ATG.Geo
