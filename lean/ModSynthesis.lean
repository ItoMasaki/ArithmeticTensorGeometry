import ModTail
import ModReal

/-! Constructing modular comparisons from real restrictions on block multiples.
The real maps only need an exponential magnitude bound. The rounding step
supplies a common dyadic denominator. -/
noncomputable section
namespace ATG.ModOrder
open Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (B i)] {X : Tensor A} {Y : Tensor B}

def Presentation (X : Tensor A) (Y : Tensor B) (r c K n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : RealMaps (Axis A n) (Axis B n) J),
    Fintype.card J ^ r ≤ 2 ^ n ∧
    (∀ i j x y, |f i j x y| ≤ 2^(K*n)) ∧
    ∀ x, ∃ z : ℤ, |(power X n x : ℝ) - 2^(c*n) * z - runReal f (power Y n) x| ≤
      ((2:ℝ)^(c*n))⁻¹

def RealBlocks (X : Tensor A) (Y : Tensor B) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ c : ℕ, 0 < c →
    ∃ p K : ℕ, 0 < p ∧ ∀ᶠ j in atTop, Presentation X Y r c K (p*j)

private theorem close_of_real {x y : ℚ} {a : ℝ} {d e : ℕ} {z : ℤ}
    (he : d+1 ≤ e) (high : |(x:ℝ) - 2^e*z - a| ≤ ((2:ℝ)^e)⁻¹)
    (low : |a - (y:ℝ)| ≤ ((2:ℝ)^e)⁻¹) : Close d x y := by
  have hg : High e ((2:ℚ)^e*z) := ⟨z,rfl⟩
  refine ⟨_, x - 2^e*z - y, hg.mono (by omega), ?_, by ring⟩
  unfold Low
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs]
  push_cast
  rw [← sub_add_sub_cancel ((x:ℝ) - 2^e*z) a (y:ℝ)]
  refine (abs_add_le _ _).trans ((add_le_add high low).trans ?_)
  rw [← two_mul]
  have hle := inv_anti₀ (by positivity : (0:ℝ) < 2^(d+1))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)
  refine (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [pow_succ]
  exact le_of_eq (by field_simp; ring)

theorem RealBlocks.batches (blocks : RealBlocks X Y) (dy : Dyadic Y) : Batches X Y := by
  obtain ⟨b,hy⟩ := dy
  intro r hr c _
  obtain ⟨p,K,hp,tests⟩ := blocks r hr (c+1) (by positivity)
  let m := ∑ i, Fintype.card (B i)
  let H := Fintype.card ι*(K+1) + (b + (m + (1 + (c+1)))) + K
  refine ⟨p,H,hp,?_⟩
  filter_upwards [tests,eventually_ge_atTop 1] with j ht hj
  let n := p*j
  have hn : 1 ≤ n := Nat.mul_pos hp hj
  obtain ⟨J,_,f,copies,hf,acc⟩ := ht
  have budget : Fintype.card ι*(K*n+1) + (b*n + (m*n + (n + (c+1)*n))) ≤ H*n := by
    unfold H
    rw [add_mul _ K, add_mul (Fintype.card ι * _), mul_assoc, add_mul K, one_mul, add_mul b, add_mul m,
      add_mul 1, one_mul]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _)) _).trans
      (Nat.le_add_right _ _)
  have power_bound (y) : Height (b*n) (power Y n y) := by
    have h := Height.prod (fun i : Fin n => hy (fun u => y u i))
    rwa [Fintype.card_fin,Nat.mul_comm] at h
  have size : Fintype.card J ≤ 2^n := (Nat.le_self_pow hr.ne' _).trans copies
  obtain ⟨g,hg,err⟩ := round_real (key_size B n) size hf power_bound budget
    (Nat.mul_le_mul_right n (Nat.le_add_left _ _))
  refine ⟨J,inferInstance,g,copies,hg,fun x => ?_⟩
  obtain ⟨z,hz⟩ := acc x
  exact close_of_real (show c*n+1 ≤ (c+1)*n by rw [add_mul,one_mul]; omega) hz (err x)

theorem RealBlocks.rel [Nonempty ι] (blocks : RealBlocks X Y) (dx : Dyadic X)
    (dy : Dyadic Y) (unit : ∃ x, X x = 1) : Rel X Y :=
  (rel_iff_batches dx dy unit).mpr (blocks.batches dy)

#print axioms RealBlocks.batches
#print axioms RealBlocks.rel

theorem Test.presentation {r c K n : ℕ} (test : Test X Y r c K n) :
    Presentation X Y r c K n := by
  obtain ⟨J,_,f,card,hf,err⟩ := test
  refine ⟨J,inferInstance,fun i j x y => (f i j x y : ℝ),card,?_,?_⟩
  · intro i j x y
    have hh := (Rat.cast_le (K := ℝ)).mpr (hf i j x y).1
    push_cast at hh
    exact hh
  · intro x
    obtain ⟨g,l,⟨z,hz⟩,hl,eq⟩ := err x
    refine ⟨z,?_⟩
    have low : |(l:ℝ)| ≤ ((2:ℝ)^(c*n))⁻¹ := by
      unfold Low at hl
      have hh := (Rat.cast_le (K := ℝ)).mpr hl
      push_cast at hh
      exact hh
    rw [eq,hz]
    simp only [run, runReal, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod,
      Rat.cast_pow, Rat.cast_ofNat, Rat.cast_intCast]
    convert low using 2
    ring

theorem Rel.real_blocks (rel : Rel X Y) : RealBlocks X Y := by
  intro r hr c hc
  obtain ⟨p,K,hp,tests⟩ := rel.batches r hr c hc
  exact ⟨p,K,hp,tests.mono fun _ h => h.presentation⟩

#print axioms Test.presentation
#print axioms Rel.real_blocks
end ATG.ModOrder
