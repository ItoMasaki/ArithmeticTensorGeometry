import LiftBudgetPlane
import LiftBudgetCount

/-! Uniform path bounds. A nonzero plane pays for its fresh positions
and one group overhead. A zero plane needs no copies downstream. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift ATG.Radix Finset
variable {ι P : Type} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type} [∀ i, Fintype (B i)]
    {b l k : ℕ} {Y : Tensor B} {S : Schedule P}

def Row [∀ i, Fintype (A i)] (Y : Tensor B) (S : Schedule P) (s : Finset (Fin b)) (d : ℤ)
    (l k j : ℕ) (f : Out A b → ℝ) :=
  Cost Y s f (2^(l*j+s.card) * (Fintype.card (Key A)+1)^S.cut)
    (S.D*(d.toNat+k*s.card+(k+1)*j))

theorem step [∀ i, Fintype (A i)] {s t : Finset (Fin b)} (ht : t ⊆ s) {d e : ℤ} {j : ℕ}
    {v : Out A b → ℤ} {f : Out A b → ℝ}
    (plane : Fits Y t S.D l k e v) (tail : Row Y S (s \ t) (d+e) l k j f) :
    Row Y S s d l k (j+1) (fun x => (v x : ℝ) * f x) := by
  obtain ⟨rep,zero|shift⟩ := plane
  · simp only [zero,Int.cast_zero,zero_mul]
    exact Cost.zero _ _ _ _
  have eq := card_sdiff_add_card_eq_card ht
  apply (Cost.split ht rep tail).mono
  · rw [← mul_assoc,← pow_add]
    have h : l+t.card+(l*j+(s \ t).card) = l*(j+1)+s.card := by rw [mul_add]; omega
    rw [h]
  · have le : (d+e).toNat ≤ d.toNat+k*(t.card+1) := by omega
    have aux : 1+((d+e).toNat+k*(s \ t).card+(k+1)*j) ≤ d.toNat+k*s.card+(k+1)*(j+1) := by
      have pay := congrArg (k * ·) eq
      dsimp only at pay
      rw [mul_add] at pay
      rw [mul_add] at le
      rw [mul_add (k+1) j]
      omega
    simpa only [mul_add,mul_one] using Nat.mul_le_mul_left S.D aux

variable [Nonempty ι] [∀ i, Fintype (A i)]
    (unit : ∃ y, Y y = 1) (hd : 2 ≤ S.D) (N : Fin b → Key A → ℝ)
    (small : ∀ i x, |N i x| ≤ 1) (v : Out A b → Values (Fin b) P)
    (planes : ∀ t q, Disjoint t q → ∀ p,
      Fits Y (t ∪ q) S.D l k (S.e p) (fun x => v x t q p))

include unit hd small in
theorem stop (s : Finset (Fin b)) (d : ℤ) (j : ℕ) (few : s.card ≤ S.cut) :
    Row Y S s d l k j (fun x => (S.D : ℝ)^d * ∏ i ∈ s, atKey N x i) := by
  have one : (1 : ℝ) ≤ S.D := by exact_mod_cast (show 1 ≤ S.D by omega)
  have mag : |(S.D : ℝ)^d| ≤ 2^(S.D*d.toNat) := by
    rw [abs_of_pos (zpow_pos (lt_of_lt_of_le zero_lt_one one) _),pow_mul]
    have h := zpow_le_zpow_right₀ one (show d ≤ (d.toNat : ℤ) by omega)
    rw [zpow_natCast] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) (radix_bits _) _)
  have hn (i) (_ : i ∈ s) (x) : |N i x| ≤ (2:ℝ)^0 := by simpa using small i x
  apply (Cost.residual unit s _ N mag hn).mono
  · exact (Nat.pow_le_pow_right (by omega) few).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  · rw [zero_mul,add_zero]
    exact Nat.mul_le_mul_left _ (by omega)

include unit hd small planes in
theorem route (hr : 0 < S.r) (s : Finset (Fin b)) (d : ℤ) (g j : ℕ)
    (a : Route (Fin b) P) (ok : S.Valid s d g a) (depth : g ≤ j ∨ s.card ≤ j) :
    Row Y S s d l k j (fun x => S.read (v x) (atKey N x) a) := by
  induction a generalizing s d g j with
  | stop u e =>
    rw [Schedule.Valid] at ok
    obtain ⟨rfl,rfl,few⟩ := ok
    exact stop unit hd N small _ _ _ few
  | step t q p rest ih =>
    cases g with
    | zero => simp [Schedule.Valid] at ok
    | succ g =>
      rw [Schedule.Valid] at ok
      obtain ⟨ht,hq,large,_,_,valid⟩ := ok
      have dis : Disjoint t q := disjoint_sdiff_self_right.mono_right hq
      have both := union_subset ht (hq.trans sdiff_subset)
      have rem : (s \ t) \ q = s \ (t ∪ q) := by ext; simp; tauto
      rw [rem] at valid
      have sz := card_le_card ht
      have stepSize := card_le_card (subset_union_left (s₁ := t) (s₂ := q))
      cases j with
      | zero => omega
      | succ j =>
        apply step both (planes t q dis p)
        exact ih _ _ _ _ valid (by rw [card_sdiff both]; omega)

#print axioms route
end ATG.Shared.Budgeted
