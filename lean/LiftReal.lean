import LiftCore

/-! Convert real or complex local realizations to real ones.
One shared Boolean choice per site records whether that site contributes
its real or imaginary part. The phase can be absorbed into one site. -/

noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset RCLike

variable {K ι : Type} [RCLike K] [Fintype ι] [DecidableEq ι]

private def part (b : Bool) (z : K) : ℝ := if b then im z else re z
private def phase (K : Type) [RCLike K] (b : Bool) : K := if b then I else 1

private theorem split_entry (z : K) :
    ∑ b : Bool, (part b z : K) * phase K b = z := by
  rw [Fintype.sum_bool, add_comm]
  simp [part,phase]

omit [DecidableEq ι] in
private theorem phase_bound (K : Type) [RCLike K] (s : ι → Bool) :
    |re (∏ i, phase K (s i))| ≤ 1 := by
  apply (abs_re_le_norm _).trans
  rw [norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) ?_
  intro i _
  unfold phase
  split
  · by_cases h : (I : K) = 0
    · simp [h]
    · exact (norm_I_of_ne_zero h).le
  · simp

private def realFactor (i₀ : ι) (s : ι → Bool) (i : ι) (z : K) : ℝ :=
  part (s i) z * (if i = i₀ then re (∏ k, phase K (s k)) else 1)

private theorem factor_bound (i₀ : ι) (s : ι → Bool) (i : ι) (z : K) :
    |realFactor i₀ s i z| ≤ ‖z‖ := by
  rw [realFactor,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) _).trans
  · unfold part
    split
    · exact abs_im_le_norm _
    · exact abs_re_le_norm _
  · split
    · exact phase_bound K s
    · simp

private theorem product_real (i₀ : ι) (f : ι → K) :
    (∑ s : ι → Bool, ∏ i, realFactor i₀ s i (f i)) = re (∏ i, f i) := by
  rw [show (∏ i, f i) = ∏ i, ∑ b : Bool, (part b (f i) : K) * phase K b from
    prod_congr rfl fun i _ => (split_entry (f i)).symm]
  rw [Fintype.prod_sum,map_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [realFactor,prod_mul_distrib,prod_ite_eq',mem_univ,if_true,
    ← ofReal_prod,re_ofReal_mul]

#print axioms product_real

variable {A B : ι → Type} [∀ i, Fintype (B i)]

/-- The number of real restrictions increases by at most one bit per
site. A multiplicative scalar of absolute value at most one on the chosen
site preserves the original bound on every local coefficient. -/
theorem Rep.real [Nonempty ι] {Y : Tensor B} {U : Data K A} {m h : ℕ}
    (p : Rep Y U m h) :
    ∃ (J : Type) (_ : Fintype J) (f : RealMaps A B J),
      Fintype.card J ≤ m * 2^(Fintype.card ι) ∧ (∀ i j x y, |f i j x y| ≤ 2^h) ∧
      ∀ x, runReal f Y x = RCLike.re (U x) := by
  obtain ⟨J,_,f,card,bound,rfl⟩ := p
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨J × (ι → Bool),inferInstance,
    fun i u x y => realFactor i₀ u.2 i (f i u.1 x y), ?_, ?_, ?_⟩
  · rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ card
  · exact fun i j x y => (factor_bound _ _ _ _).trans (bound i j.1 x y)
  · intro x
    simp only [runK,runReal,Fintype.sum_prod_type,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul,product_real i₀ (fun i => f i j (x i) (y i))]
    simp only [mul_re,ratCast_re,ratCast_im,mul_zero,sub_zero]

#print axioms Rep.real
variable [Nonempty ι]
  {X : Tensor A} {Y : Tensor B} {r c L n m h : ℕ} {U : Data K (Axis A n)}

theorem Rep.presentation (p : Rep (power Y n) U m h)
    (copies : (m * 2^Fintype.card ι)^r ≤ 2^n) (ht : h ≤ L*n)
    (err : ∀ x, ∃ z : ℤ, ‖(power X n x : K) - 2^(c*n) * z - U x‖ ≤ ((2:ℝ)^(c*n))⁻¹) :
    Presentation X Y r c L n := by
  obtain ⟨J,_,f,hj,hf,eq⟩ := p.real
  refine ⟨J,inferInstance,f,(Nat.pow_le_pow_left hj _).trans copies,
    fun i j x y => (hf i j x y).trans (pow_le_pow_right₀ (by norm_num) ht), ?_⟩
  intro x
  obtain ⟨z,hz⟩ := err x
  refine ⟨z,?_⟩
  rw [eq]
  have E : (2:K)^(c*n) * z = ((2^(c*n) * z : ℝ) : K) := by
    rw [ofReal_mul,ofReal_pow,ofReal_ofNat,ofReal_intCast]
  rw [E] at hz
  simpa only [map_sub,ratCast_re,ofReal_re] using (abs_re_le_norm _).trans hz

theorem Rep.ordinary_presentation (p : Rep (power Y n) U m h)
    (copies : (m * 2^Fintype.card ι)^r ≤ 2^n) (ht : h ≤ L*n)
    (err : ∀ x, ‖(power X n x : K) - U x‖ ≤ ((2:ℝ)^(c*n))⁻¹) :
    Presentation X Y r c L n :=
  p.presentation copies ht (fun x => ⟨0,by simpa using err x⟩)
#print axioms Rep.presentation
#print axioms Rep.ordinary_presentation
end ATG.Lift
