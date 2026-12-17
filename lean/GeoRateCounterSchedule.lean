import GeoFourNetwork

/-! Sending r independent copies of a binary network per supply position.
A word has n*r selector bits but only n slots. Batch each wire across
all occurrences of its selector, then split the batch over slots with
r times the original capacity. The rounding cost stays bounded in n. -/
namespace ATG.Geo.RepeatNetwork
open ATG.ModOrder ATG.Precision Finset Filter
open scoped Classical

variable {I B : Type} {n r d : ℕ} {bits : B → ℕ}

abbrev Word (n r : ℕ) := Fin n × Fin r → Fin 2

abbrev DataWord (Z : B → Type) (n r : ℕ) := Fin n × Fin r → (b : B) → Z b

abbrev Batch (Z : B → Type) (w : Word n r) (g : Fin 2 × B) :=
  {j // w j = g.1} → Z g.2

def Slots (x : I → ℕ) (Z : B → Type) (edge : Fin 2 → B → I)
    (w : Word n r) : Prop :=
  ∃ (p : Fin n → I) (g : Fin n → Fin 2 × B)
    (enc : (j : Fin n) → Batch Z w (g j) → Fin (2^(x (p j) * r))),
    (∀ j, p j = edge (g j).1 (g j).2) ∧
    ∀ a (v u : Batch Z w a), (∀ j (e : g j = a),
      enc j (e.symm ▸ v) = enc j (e.symm ▸ u)) → v = u

variable [Fintype B]

private theorem schedule_count (room : (∑ b, bits b) < d)
    (large : Fintype.card (Fin 2 × B) * d ≤ n) (hr : 0 < r) (w : Word n r) :
    (∑ g : Fin 2 × B, (Fintype.card {j // w j = g.1} * bits g.2 / (d*r) + 1)) ≤ n := by
  let m (a : Fin 2) := Fintype.card {j // w j = a}
  have total : ∑ a, m a = n*r := by
    simpa [m] using Fintype.sum_fiberwise w (fun _ => (1:ℕ))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.zero_lt_of_lt room) hr)
  rw [sum_mul]
  calc
    _ ≤ ∑ g : Fin 2 × B, (m g.1 * bits g.2 + d*r) := by
      refine sum_le_sum fun g _ => ?_
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    _ = n*r * (∑ b, bits b) + Fintype.card (Fin 2 × B) * (d*r) := by
      rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,Fintype.sum_prod_type]
      simp only [← mul_sum,← sum_mul,total]
    _ ≤ n*r * ((∑ b, bits b) + 1) := by
      rw [mul_add,mul_one,← mul_assoc (Fintype.card _) d]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right r large) _
    _ ≤ n*r*d := Nat.mul_le_mul_left _ room
    _ = _ := by rw [mul_assoc,mul_comm r d]

variable [Nonempty B] {Z : B → Type} [∀ b, Fintype (Z b)]
    {x : I → ℕ} {edge : Fin 2 → B → I}

theorem schedule (hr : 0 < r) (size : ∀ b, Fintype.card (Z b) ≤ 2^bits b)
    (cap : ∀ a b, x (edge a b) = d) (room : (∑ b, bits b) < d) :
    ∀ᶠ n in atTop, ∀ w : Word n r, Slots x Z edge w := by
  filter_upwards [eventually_ge_atTop (Fintype.card (Fin 2 × B) * d)] with n large
  intro w
  let count (g : Fin 2 × B) := Fintype.card {j // w j = g.1} * bits g.2 / (d*r) + 1
  let D := Σ g, Fin (count g)
  have fit : Fintype.card D ≤ Fintype.card (Fin n) := by
    simpa only [D,Fintype.card_sigma,Fintype.card_fin,count] using schedule_count room large hr w
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fit
  letI : Nonempty D := ⟨⟨(0,Classical.arbitrary B),⟨0,Nat.succ_pos _⟩⟩⟩
  let slot : Fin n → D := Function.invFun e
  have onto : Function.Surjective slot := Function.invFun_surjective e.injective
  have batch (g : Fin 2 × B) : Nonempty (Batch Z w g ↪
      (Fin (count g) → Fin (2^(x (edge g.1 g.2)*r)))) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold Batch
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,cap]
    refine (Nat.pow_le_pow_left (size _) _).trans ?_
    rw [← pow_mul,← pow_mul,mul_comm (bits g.2)]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.lt_mul_div_succ _ (Nat.mul_pos (Nat.zero_lt_of_lt room) hr)).le
  let code (g) := Classical.choice (batch g)
  refine ⟨fun j => edge (slot j).1.1 (slot j).1.2,fun j => (slot j).1,
    fun j v => code (slot j).1 v (slot j).2,fun _ => rfl,?_⟩
  intro a v u eq
  apply (code a).injective
  funext k
  have recovers (b : D) : ∀ h : b.1 = a,
      code b.1 (h.symm ▸ v) b.2 = code b.1 (h.symm ▸ u) b.2 := by
    obtain ⟨j,rfl⟩ := onto b
    exact eq j
  exact recovers ⟨a,k⟩ rfl

#print axioms schedule
end ATG.Geo.RepeatNetwork
