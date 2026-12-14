import LiftSum
import LiftJoin
import LiftFlatten

/-! All retained words share an explicit total copy budget. On the error
positions, each output key takes one copy pinned at a unit input. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {A B : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [CharZero K] [Nonempty ι] [DecidableEq ι] in
/-- A finite tensor admits an exponential bound chosen after fixing the block. -/
theorem data_bound (N : Data K A) : ∃ G : ℕ, ∀ u, ‖N u‖ ≤ 2^G := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun u => ‖N u‖)).bddAbove
  obtain ⟨G,hG⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  exact ⟨G,fun u => (hM ⟨u,rfl⟩).trans hG.le⟩

/-- The magnitude of the error tensor affects the coefficient budget
but does not contribute to the number of copies. -/
theorem rep_retained_bounded {X : Tensor B} {Z N : Data K A} {L H d G : ℕ}
    (unit : ∃ y, X y = 1) (dim : Fintype.card (Key A) ≤ 2^d)
    (small : ∀ u, ‖N u‖ ≤ 2^G)
    (batch : ∀ a : ℕ, Rep (power X a) (powK Z a) (2^(L+a)) (H*(a+1)))
    (b R : ℕ) :
    Rep (power X b) (fun x : Key (Axis A b) =>
      retained (fun j => Z (fun i => x i j)) (fun j => N (fun i => x i j)) (R+1))
      (2^(b + (d*R + (L+b)))) (G*b + H*(b+1)) := by
  let D := (univ : Finset (Fin b)).powerset.filter (fun s => s.card < R+1)
  let U (s : Finset (Fin b)) (x : Key (Axis A b)) :=
    word (fun j => Z (fun i => x i j)) (fun j => N (fun i => x i j)) s
  have count : Fintype.card ↥D ≤ 2^b := by
    rw [Fintype.card_coe]
    simpa using card_filter_le (univ : Finset (Fin b)).powerset (fun s => s.card < R+1)
  have branch (s : ↥D) :
      Rep (power X b) (U s.val) (2^(d*R+(L+b))) (G*b + H*(b+1)) := by
    have hs : s.val.card ≤ R := Nat.le_of_lt_succ (mem_filter.mp s.property).2
    have mass : ∀ x, ‖powK N s.val.card x‖ ≤ 2^(G*s.val.card) := by
      intro x
      rw [powK, norm_prod, pow_mul]
      simpa using (prod_le_prod (s := univ) (f := fun j => ‖N (fun i => x i j)‖)
        (g := fun _ => (2:ℝ)^G) (fun _ _ => norm_nonneg _) (fun _ _ => small _))
    have dense := Rep.dense (power_unit unit s.val.card) mass
    have size : Fintype.card (Key (Axis A s.val.card)) ≤ 2^(d*R) := by
      rw [Fintype.card_congr (transposeKeys A _), Fintype.card_fun, Fintype.card_fin, pow_mul]
      exact (Nat.pow_le_pow_left dim _).trans (Nat.pow_le_pow_right (by positivity) hs)
    apply (Rep.word s.val dense (batch _)).mono
    · rw [pow_add 2 (d*R)]
      exact Nat.mul_le_mul size (Nat.pow_le_pow_right (by decide) (by omega))
    · have le : s.val.card ≤ b := by simpa using card_le_univ s.val
      exact Nat.add_le_add (Nat.mul_le_mul_left G le) (Nat.mul_le_mul_left H (by omega))
  have total := Rep.sum (U := fun s : ↥D => U s.val) branch
  rw [pow_add]
  convert total.mono (Nat.mul_le_mul_right _ count) le_rfl using 1
  funext x
  unfold retained
  exact (sum_attach D (fun s => U s x)).symm

theorem rep_retained {X : Tensor B} {Z N : Data K A} {L H d : ℕ}
    (unit : ∃ y, X y = 1) (dim : Fintype.card (Key A) ≤ 2^d)
    (small : ∀ u, ‖N u‖ ≤ 1)
    (batch : ∀ a : ℕ, Rep (power X a) (powK Z a) (2^(L+a)) (H*(a+1)))
    (b R : ℕ) :
    Rep (power X b) (fun x : Key (Axis A b) =>
      retained (fun j => Z (fun i => x i j)) (fun j => N (fun i => x i j)) (R+1))
      (2^(b + (d*R + (L+b)))) (H*(b+1)) := by
  simpa only [zero_mul,zero_add] using
    rep_retained_bounded (G := 0) (N := N) unit dim (by simpa using small) batch b R

#print axioms data_bound
#print axioms rep_retained_bounded
#print axioms rep_retained
end ATG.Lift
