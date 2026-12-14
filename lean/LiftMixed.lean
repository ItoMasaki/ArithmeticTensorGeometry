import LiftJoin
import LiftRetain

/-! Two nested cutoffs keep few high positions first, then few low
positions among the remaining ones. We build all local maps for these
retained terms with explicit copy and magnitude budgets. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset

def rest {b : ℕ} (s : Finset (Fin b)) : Fin (b - s.card) ≃ {i // i ∉ s} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl]; simp)).symm

def mix {K : Type} [NormedField K] {b : ℕ} (A P N : Fin b → K) (r : ℕ) :=
  ∑ s ∈ (univ : Finset (Fin b)).powerset with s.card < r,
    (∏ i ∈ s, P i) * retained (fun i => A (rest s i)) (fun i => N (rest s i)) r

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {A B : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- The magnitude of the high array contributes only to the map budget,
whereas both cutoffs contribute to the number of copies. -/
theorem rep_mix {X : Tensor B} {Z P N : Data K A} {L H d G : ℕ}
    (unit : ∃ y, X y = 1) (dim : Fintype.card (Key A) ≤ 2^d)
    (big : ∀ u, ‖P u‖ ≤ 2^G) (small : ∀ u, ‖N u‖ ≤ 1)
    (batch : ∀ a : ℕ, Rep (power X a) (powK Z a) (2^(L+a)) (H*(a+1)))
    (b R : ℕ) :
    Rep (power X b) (fun x : Key (Axis A b) =>
      mix (fun j => Z (fun i => x i j)) (fun j => P (fun i => x i j))
        (fun j => N (fun i => x i j)) (R+1))
      (2^(b + (d*R + (b + (d*R + (L+b)))))) (G*b+H*(b+1)) := by
  let D := (univ : Finset (Fin b)).powerset.filter (fun s => s.card < R+1)
  let U (s : Finset (Fin b)) (x : Key (Axis A b)) :=
    (∏ j ∈ s, P (fun i => x i j)) *
      retained (fun j => Z (fun i => x i (rest s j)))
        (fun j => N (fun i => x i (rest s j))) (R+1)
  have count : Fintype.card ↥D ≤ 2^b := by
    rw [Fintype.card_coe]
    simpa using card_filter_le (univ : Finset (Fin b)).powerset (fun s => s.card < R+1)
  have branch (s : ↥D) :
      Rep (power X b) (U s.val) (2^(d*R + (b + (d*R + (L+b))))) (G*b + H*(b+1)) := by
    have hs : s.val.card ≤ R := Nat.le_of_lt_succ (mem_filter.mp s.property).2
    have mass : ∀ x, ‖powK P s.val.card x‖ ≤ 2^(G*s.val.card) := by
      intro x
      rw [powK, norm_prod, pow_mul]
      simpa using (prod_le_prod (s := univ) (f := fun j => ‖P (fun i => x i j)‖)
        (g := fun _ => (2:ℝ)^G) (fun _ _ => norm_nonneg _) (fun _ _ => big _))
    have dense := Rep.dense (power_unit unit s.val.card) mass
    have size : Fintype.card (Key (Axis A s.val.card)) ≤ 2^(d*R) := by
      rw [Fintype.card_congr (transposeKeys A _), Fintype.card_fun, Fintype.card_fin, pow_mul]
      exact (Nat.pow_le_pow_left dim _).trans (Nat.pow_le_pow_right (by positivity) hs)
    let e := (Equiv.sumCongr s.val.equivFin.symm (rest s.val)).trans
      (Equiv.sumCompl (fun i => i ∈ s.val))
    have p := dense.join (rep_retained unit dim small batch (b-s.val.card) R) e
    have le : s.val.card ≤ b := by simpa using card_le_univ s.val
    rw [pow_add 2 (d*R)]
    convert p.mono (Nat.mul_le_mul size (Nat.pow_le_pow_right (by decide)
      (show b - s.val.card + (d*R + (L + (b - s.val.card))) ≤ b + (d*R + (L+b)) by omega)))
      (Nat.add_le_add (Nat.mul_le_mul_left G le)
        (Nat.mul_le_mul_left H (show b - s.val.card + 1 ≤ b + 1 by omega))) using 1
    funext x
    unfold U powK
    rw [prod_subtype (p := fun i => i ∈ s.val) s.val (fun _ => Iff.rfl),
      ← s.val.equivFin.symm.prod_comp]
    rfl
  have total := Rep.sum (U := fun s : ↥D => U s.val) branch
  rw [pow_add]
  convert total.mono (Nat.mul_le_mul_right _ count) le_rfl using 1
  funext x
  unfold mix
  exact (sum_attach D (fun s => U s x)).symm

#print axioms rep_mix
end ATG.Lift
