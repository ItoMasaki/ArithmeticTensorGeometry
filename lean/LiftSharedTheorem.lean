import LiftSharedGroups

/-! One real restriction for all output keys. The copy type and all
local matrices are chosen before the output coordinate is quantified. -/
noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Lift ATG.Radix Finset Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {Y : Tensor B} {D : ℕ}

theorem simultaneous (hd : 2 ≤ D) (even : 2 ∣ D) (unit : ∃ y, Y y = 1)
    (L C g a H₀ : ℕ) (charge : 4*(H₀+1) ≤ D^a) :
    let F := L+(C+a)+3*(g+1)
    let n := Fintype.card ι
    ∀ᶠ b : ℕ in atTop, ∀ (X N : Fin b → Key A → ℝ) (Z T : Fin b → Key A → ℤ)
      (r h M cut H W Q : ℕ) (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
      (∀ i k, (Z i k : ℝ) = X i k + N i k) →
      (∀ i k, ∃ z : ℤ, (D : ℝ)^h * X i k = z) →
      (∀ i k, |N i k| ≤ ν) → 0 < Q → M ≤ H₀*b → b ≤ g*r → 1 ≤ W →
      (∀ t q x, |signedGroup X t q x| ≤ (D : ℝ)^H) →
      (∀ t q, Disjoint t q → ExactBlock Y (t ∪ q) (signedGroup X t q) D H W) →
      gain D H W n (upper M g n H) (cap D b W n g) ≤ (D : ℝ)^(L*b) →
      (D : ℝ)^(M+h*(r-1))*cap D b W n g*ν^(cut+1) ≤ ((D : ℝ)^((C+a+3*(g+1))*b))⁻¹ →
      let S := control ι D M h r cut H (F*b)
      ∃ (v : Out A b → Values (Fin b) (ι → Fin (F*b)))
        (J : Type) (_ : Fintype J) (maps : Local ℝ (Axis A b) (Axis B b) J),
        (∀ t q, Disjoint t q → ∀ p, OnBlock Y (t ∪ q) (fun x => (v x t q p : ℝ))) ∧
        (∀ x, runK maps (power Y b) x =
          S.whole hd Q g (v x) (atKey N x) (atInt Z x) (atInt T x)) ∧
        ∀ x : Out A b, ∃ z : ℤ,
          |(∏ i, ((atInt Z x i : ℝ) + (D : ℝ)^Q * atInt T x i)) -
            ((2 : ℝ)^M * z + runK maps (power Y b) x)| ≤ ((D : ℝ)^(C*b))⁻¹ := by
  intro F n
  filter_upwards [linearPrecision hd L (C+a) g n] with b fit
  intro X N Z T r h M cut H W Q ν nn un split grid small hq hm fuel hw bound blocks amp err S
  obtain ⟨v,hv,planes⟩ := prepare hd hw (F*b) X bound blocks
  obtain ⟨_,_,J,inst,maps,_,_,eq⟩ := whole_maps unit S v N planes hd Q g Z T
  refine ⟨v,J,inst,maps,planes,fun x => congrFun eq x,fun x => ?_⟩
  obtain ⟨z,hz⟩ := sharedError hd (atKey X x) (atKey N x) (atInt Z x) (atInt T x)
    g r h M cut H W Q (F*b) ν nn un (fun i => split i _) (fun i => grid i _)
    (fun i => small i _) fuel (v x) (hv x)
  have pos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have cap₀ : 0 ≤ cap D b W n g := by unfold cap; positivity
  have target := fit (gain D H W n (upper M g n H) (cap D b W n g)) _ (by unfold gain; positivity) amp err
  have identity : (D : ℝ)^upper M g n H * cap D b W n g * loss D H W n (F*b) =
      gain D H W n (upper M g n H) (cap D b W n g) * ((D : ℝ)^(F*b))⁻¹ := by
    unfold gain loss
    ring
  change |_ - ((D : ℝ)^M * z + S.whole hd Q g (v x) (atKey N x) (atInt Z x) (atInt T x))| ≤
    ((survivors (Fin b) M Q).card : ℝ) * total b ((F*b)^n) g
      (max _ ((D : ℝ)^upper M g n H * cap D b W n g * loss D H W n (F*b))) at hz
  rw [identity] at hz
  have final := hz.trans ((mul_le_mul_of_nonneg_left target (Nat.cast_nonneg _)).trans
    (final_error hd hq hm charge))
  obtain ⟨k,hk⟩ := even
  refine ⟨(k : ℤ)^M*z,?_⟩
  have lattice : (D : ℝ)^M * z = (2 : ℝ)^M * (((k : ℤ)^M*z : ℤ) : ℝ) := by
    rw [hk]
    push_cast
    rw [mul_pow,mul_assoc]
  rw [lattice] at final
  rw [eq]
  exact final

#print axioms simultaneous
end ATG.Shared
