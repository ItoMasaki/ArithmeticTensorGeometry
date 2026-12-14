import ModRounding
import ModTrans

/-! Separation at zero in the modular preorder. An error rate strictly
above the height rate forces each repeated coordinate of the target
to vanish. The argument also works on an empty set of sites. -/
namespace ATG.ModOrder
open Filter Finset

/-- Two spare bits suffice to distinguish a height-bounded number from
zero even with both types of error. -/
theorem Height.eq_zero_of_close {x : ℚ} {h : ℕ} (hx : Height h x)
    (err : Close (h+2) x 0) : x = 0 := by
  obtain ⟨g,l,⟨z,hz⟩,hl,he⟩ := err
  have one : (1 : ℚ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have small : |l| ≤ 1 := by simpa [Low] using hl.mono (Nat.zero_le _)
  have gz : z = 0 := by
    by_contra ne
    have big : (1 : ℚ) ≤ |(z:ℚ)| := by
      exact_mod_cast (show 1 ≤ |z| by have hp := abs_pos.mpr ne; omega)
    have lim : |g| ≤ 2^h + 1 := by
      rw [show g = x + -l by linarith only [he]]
      exact (abs_add_le _ _).trans (add_le_add hx.1 (by simpa using small))
    rw [hz, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℚ)^(h+2)), pow_add] at lim
    linarith only [lim, one, mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ (2 : ℚ)^h)]
  have eq : x = l := by simpa [hz,gz] using he
  have low : |x| * 2^(h+2) ≤ (1 : ℚ) := by
    rw [eq, ← le_div_iff₀ (by positivity), one_div]
    exact hl
  obtain ⟨w,hw⟩ := hx.2
  have wz : w = 0 := by
    by_contra ne
    have big : (1 : ℚ) ≤ |(w:ℚ)| := by
      exact_mod_cast (show 1 ≤ |w| by have hp := abs_pos.mpr ne; omega)
    rw [← hw,abs_mul,abs_of_pos (by positivity : 0 < (2:ℚ)^h)] at big
    rw [pow_add] at low
    linarith only [low,big]
  rw [wz, Int.cast_zero] at hw
  exact (mul_eq_zero.mp hw).resolve_right (by positivity)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (B i)]

theorem Rel.eq_zero {X : Tensor A} (h : Rel X (0 : Tensor B)) : X = 0 := by
  obtain ⟨k,hk⟩ := h.1
  obtain ⟨K,hK⟩ := h.2.2 1 (by decide) (k+2) (by omega)
  obtain ⟨n,test,hn⟩ := (hK.and (eventually_ge_atTop 1)).exists
  obtain ⟨J,_,f,_,_,acc⟩ := test
  have pn : n ≠ 0 := by omega
  have zz : power (0 : Tensor B) n = 0 := by
    funext y
    simp [power,pn]
  rw [zz] at acc
  funext x
  have bound := Height.prod (fun _ : Fin n => hk x)
  rw [Fintype.card_fin, Nat.mul_comm n k,prod_const,card_univ,Fintype.card_fin] at bound
  have rate : k*n + 2 ≤ (k+2)*n := by rw [add_mul]; omega
  have close := (acc.mono rate) (fun i _ => x i)
  have van : X x ^ n = 0 := bound.eq_zero_of_close (by simpa [power,run] using close)
  by_contra nonzero
  exact pow_ne_zero n nonzero van

theorem Rel.zero_left (A : ι → Type) {Y : Tensor B} (hy : Dyadic Y) :
    Rel (0 : Tensor A) Y := by
  refine ⟨⟨0,fun _ => Height.zero _⟩,hy,fun r hr _ _ => ⟨0,?_⟩⟩
  apply Eventually.of_forall
  intro n
  apply test_of_exact (f := (fun _ j _ _ => nomatch j : Maps A B Empty))
  · simp [hr.ne']
  · intro i j; exact j.elim
  · funext x; simp [run]

theorem rel_zero_iff {X : Tensor A} : Rel X (0 : Tensor B) ↔ X = 0 := by
  refine ⟨Rel.eq_zero,fun h => ?_⟩
  rw [h]
  exact Rel.zero_left A ⟨0,fun _ => Height.zero _⟩

#print axioms Height.eq_zero_of_close
#print axioms Rel.eq_zero
#print axioms Rel.zero_left
#print axioms rel_zero_iff
end ATG.ModOrder
