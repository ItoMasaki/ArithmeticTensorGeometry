import LiftError

/-! Retain only words with few high factors when the other factors
are integral. Divisibility of the entire discarded sum follows without
any upper bound on the magnitudes of the coefficients. -/
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset

variable {K : Type} [RCLike K]

theorem discarded_multiple {b q r C : ℕ} (Z P : Fin b → K)
    (hz : ∀ i, ∃ z : ℤ, Z i = (z : K))
    (hp : ∀ i, ∃ z : ℤ, P i = (2:K)^q * z) (room : C ≤ q * r) :
    ∃ z : ℤ, discarded Z P r = (2:K)^C * z := by
  choose a ha using hz
  choose p hP using hp
  let w (s : Finset (Fin b)) : ℤ :=
    2^(q*s.card-C) * (∏ i ∈ s, p i) * ∏ i ∈ univ \ s, a i
  refine ⟨∑ s ∈ (univ : Finset (Fin b)).powerset with r ≤ s.card, w s, ?_⟩
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have le : C ≤ q*s.card := room.trans (Nat.mul_le_mul_left _ (mem_filter.mp hs).2)
  unfold word w
  simp_rw [ha,hP]
  rw [prod_mul_distrib,prod_const,← pow_mul]
  push_cast
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le le]

variable {ι : Type} {A : ι → Type}

theorem retained_high {n c D : ℕ} {X : Tensor A} {Z P : Data K (Axis A n)}
    (hD : 0 < D) (eq : ∀ x, (power X n x : K) = Z x + P x)
    (hz : ∀ x, ∃ z : ℤ, Z x = (z : K))
    (high : ∀ x, ∃ z : ℤ, P x = (2:K)^(c*D*n) * z)
    (b : ℕ) (x : Key (Axis A (n*b))) :
    ∃ z : ℤ, (power X (n*b) x : K) - 2^(c*(n*b))*z -
      retained (fun j => Z (fun i => chunk A n b x i j))
        (fun j => P (fun i => chunk A n b x i j)) (b/D+1) = 0 := by
  let u (j : Fin b) : Key (Axis A n) := fun i => chunk A n b x i j
  have split : (power X (n*b) x : K) = ∏ j, (Z (u j) + P (u j)) := by
    rw [← power_chunk X n b x, power, Rat.cast_prod]
    exact prod_congr rfl fun j _ => eq (u j)
  have cover : b ≤ D*(b/D+1) := by
    rw [mul_add,mul_one,mul_comm D]
    exact (Nat.lt_div_mul_add (a := b) hD).le
  have room : c*(n*b) ≤ c*D*n*(b/D+1) := by
    apply (Nat.mul_le_mul_left c (Nat.mul_le_mul_left n cover)).trans
    exact le_of_eq (by ring)
  obtain ⟨z,hz'⟩ := discarded_multiple (fun j => Z (u j)) (fun j => P (u j))
    (fun j => hz (u j)) (fun j => high (u j)) room
  refine ⟨z, ?_⟩
  rw [split,expand _ _ (b/D+1),hz',add_sub_cancel_right]
  exact sub_self _

#print axioms discarded_multiple
#print axioms retained_high
end ATG.Lift
