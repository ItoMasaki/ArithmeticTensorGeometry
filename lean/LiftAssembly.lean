import LiftHistory
import LiftExponent
import LiftReal
import LiftRemainder

/-! Final assembly for digit expansions. This proves the implication
from a finite family of branch identities and local maps to the modular
comparison. Producing those identities by recursive digit expansion is
a separate problem. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Filter Finset

abbrev Steps (n b j h : ℕ) := History b (Branch.generations n h j) ×
    Fin (Branch.generations n h j + 2)
abbrev Paths (n b j h M : ℕ) := ExponentPlan b (M*n) × Steps n b j h

variable {ι I K : Type} [RCLike K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] {S : I → Finset ι} {x : I → ℕ} {A : ι → Type}
    {X : Tensor A} {n b j h M k r c L : ℕ}

/-- Per-path data before encoding the choices or summing the errors.
A missing path can be filled with the zero map. The integer coefficient
is unrestricted and can depend on the output. -/
def Expansion (K : Type) [RCLike K] (X : Tensor A) (S : I → Finset ι) (x : I → ℕ)
    (n b j h M k r c L : ℕ) : Prop :=
  ∃ (a : ℕ) (U : Paths n b j h M → Data K (Axis A (n*b))),
    a^(4*r) ≤ 2^(n*b) ∧
    (∀ p, Rep (power (supply S x 0).entries (n*b)) (U p) a (L*(n*b))) ∧
    ∀ u, ∃ (z : ℤ) (E : Paths n b j h M → K),
      (power X (n*b) u : K) =
        2^(c*(n*b))*z + ∑ p, (U p u + E p) ∧
      ∀ p, ‖E p‖ ≤ ((2:ℝ)^((c+(k+2))*(n*b)))⁻¹

theorem total_error {T : Type} [Fintype T] (E : T → K) {d C : ℕ}
    (card : Fintype.card T ≤ 2^d)
    (small : ∀ p, ‖E p‖ ≤ ((2:ℝ)^(C+d))⁻¹) :
    ‖∑ p, E p‖ ≤ ((2:ℝ)^C)⁻¹ := by
  have size : (Fintype.card T : ℝ) ≤ 2^d := by exact_mod_cast card
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => small p)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by field_simp; ring)

theorem Expansion.presentation
    (a : Expansion K X S x n b j h M k r c L)
    {s : ℕ} (hr : 0 < r) (hn : 0 < n) (sel : 2+h ≤ 2^(k*n+s+1))
    (stop : Branch.generations n h j + 2 ≤ 2^b)
    (digits : Fintype.card (ExponentPlan b (M*n))^(4*r) ≤ 2^(n*b))
    (steps : (7+j+s)*b*(4*r) ≤ n*b) (sites : Fintype.card ι*(4*r) ≤ n*b) :
    Presentation X (supply S x k).entries r c L (n*b) := by
  obtain ⟨m,U,hm,maps,eq⟩ := a
  have row (e : ExponentPlan b (M*n)) := Rep.pack_partial_history
    (S := S) (x := x) (U := fun t => U (e,t)) hn sel stop (Function.Embedding.refl _)
    (fun t => maps (e,t))
  have rep := Rep.sum row
  have four : 4*r = 2*(2*r) := by omega
  have hs : (2^((7+j+s)*b))^(4*r) ≤ 2^(n*b) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) steps
  have hi : (2^Fintype.card ι)^(4*r) ≤ 2^(n*b) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) sites
  have copies : (Fintype.card (ExponentPlan b (M*n)) * (m * 2^((7+j+s)*b)) *
      2^Fintype.card ι)^r ≤ 2^(n*b) := by
    rw [← mul_assoc, mul_assoc (Fintype.card _ * m)]
    rw [four] at digits hm hs hi
    exact combine_counts (combine_counts digits hm) (combine_counts hs hi)
  apply rep.presentation copies le_rfl
  intro u
  obtain ⟨z,E,he,small⟩ := eq u
  have count : Fintype.card (Paths n b j h M) ≤ 2^((k+2)*(n*b)) := by
    rw [Fintype.card_prod]
    have cd := (Nat.le_self_pow (by positivity : 4*r ≠ 0) _).trans digits
    have ch := partial_history_count hn sel stop
    refine (Nat.mul_le_mul cd ch).trans ?_
    rw [← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have le := (Nat.le_mul_of_pos_right ((7+j+s)*b) (show 0 < 4*r by positivity)).trans steps
    rw [add_mul k]
    omega
  refine ⟨z,?_⟩
  rw [he,add_sub_cancel_left,sum_add_distrib,Fintype.sum_prod_type (fun p => U p u),
    add_sub_cancel_left]
  apply total_error E count
  simpa only [add_mul c] using small

#print axioms total_error
#print axioms Expansion.presentation

/-- The branch generator need only work at arbitrarily large lengths n.
It may choose a coefficient budget after n is fixed. The selector
condition allows arbitrarily small positive slack, including at k = 0. -/
theorem from_expansions [∀ i, Fintype (A i)] [Nonempty I] (dx : Dyadic X)
    (build : ∀ r c : ℕ, 0 < r → 0 < c → ∃ j M : ℕ, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ n h L : ℕ, N ≤ n ∧ bits (2+h) ≤ ((k:ℝ)+ε)*n ∧
        ∀ᶠ b : ℕ in atTop, Expansion K X S x n b j h M k r c L) :
    Rel X (supply S x k).entries := by
  refine Batches.rel_of_supply_unit (RealBlocks.batches ?_ (supply S x k).dyadic)
    dx (supply S x k).dyadic (supply_unit S x k)
  intro r hr c hc
  obtain ⟨j,M,blocks⟩ := build r c hr hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (exponent_rate M (4*r))
  obtain ⟨n,h,L,hn,sel,plans⟩ := blocks (1/(8*r:ℝ)) (by positivity) (N + (7+j)*(8*r) + 1)
  obtain ⟨s,cost,extra⟩ := selector_slack hr sel
  have room : (7+j+s)*(4*r) ≤ n := by
    rw [add_mul (7+j) s]
    rw [show 8*r = 4*r + 4*r by omega, mul_add] at extra
    have h : (7+j)*(8*r) = (7+j)*(4*r) + (7+j)*(4*r) := by ring
    omega
  have pos : 0 < n := by omega
  refine ⟨n,L,pos,?_⟩
  filter_upwards [plans,eventually_ge_atTop (Branch.generations n h j + 2),
    eventually_ge_atTop (Fintype.card ι*(4*r))] with b plan stop sites
  apply plan.presentation hr pos cost (stop.trans Nat.lt_two_pow_self.le)
    (hN n (by omega) b) _ (sites.trans (Nat.le_mul_of_pos_left _ pos))
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ room

#print axioms from_expansions
end ATG.Lift
