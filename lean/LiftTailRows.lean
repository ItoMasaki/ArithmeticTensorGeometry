import LiftBudgetHistory
import LiftSharedTheorem
import LiftTailError
import LiftTailMass
import LiftTailPay
import LiftTailRate

/-! One real restriction for all output keys. The copy type and all
local matrices are chosen before the output coordinate is quantified. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift ATG.Radix Finset Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {Y : Tensor B} {D : ℕ}

theorem tail_rows (hd : 2 ≤ D) (even : 2 ∣ D) (unit : ∃ y, Y y = 1)
    (L C g a H₀ G e R : ℕ) (charge : 4*(H₀+1) ≤ D^a) (hg : 2+2*g ≤ D^G)
    (card : Fintype.card (Key B) ≤ D^e) (supply : ∀ z, |(Y z : ℝ)| ≤ (D : ℝ)^R) :
    let F := L+(C+a+(G+1))
    let n := Fintype.card ι
    ∀ᶠ b : ℕ in atTop, ∀ (X N : Fin b → Key A → ℝ) (Z T : Fin b → Key A → ℤ)
      (r h M cut H W Q l k : ℕ),
      (l+D*n)*(g+1) ≤ b →
      (∀ i k, (Z i k : ℝ) = X i k + N i k) →
      (∀ i k, ∃ z : ℤ, (D : ℝ)^h * X i k = z) →
      (∀ i k, |N i k| ≤ ((D : ℝ)^Q)⁻¹) → 0 < Q → M ≤ H₀*b → b ≤ g*r → h*(r-1) ≤ H₀*b → 1 ≤ W →
      (∀ t q x, |signedGroup X t q x| ≤ (D : ℝ)^H) →
      (∀ t q, Disjoint t q → Source Y (t ∪ q) (signedGroup X t q) D H W l k) →
      gain D H W n (upper M g n H) (cap D b W n g) ≤ (D : ℝ)^(L*b) →
      (H₀+H₀+2+(1+e+R)+(C+a+(G+1)))*b ≤ Q*(cut+1) →
      let S := control ι D M h r cut H (F*b)
      let paths := S.histories (Fin b) Q g
      ∃ v : Out A b → Values (Fin b) (ι → Fin (F*b)),
        let term := fun a x => S.replayTerm hd (v x) (atKey N x) (atInt Z x) (atInt T x) a
        (∀ a ∈ paths, Rep (power Y b) (term a)
          (copies (Fintype.card (Key A)) b l g cut M Q) (height D b (n*k) M)) ∧
        ∀ x : Out A b, ∃ z : ℤ,
          |(∏ i, ((atInt Z x i : ℝ) + (D : ℝ)^Q * atInt T x i)) -
            ((2 : ℝ)^M * z + (paths.map (fun a => term a x)).sum)| ≤ ((D : ℝ)^(C*b))⁻¹ := by
  intro F n
  filter_upwards [nodes_rate hd hg n F,eventually_ge_atTop 1] with b fit hb
  intro X N Z T r h M cut H W Q l k over split grid small hq hm fuel den hw bound blocks amp err S paths
  obtain ⟨v,hv,planes⟩ := prepare hd hw (F*b) X bound blocks
  have hr : 0 < r := by
    by_contra! zero
    rw [show r = 0 by omega,mul_zero] at fuel
    omega
  have one : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have pos := lt_of_lt_of_le zero_lt_one one
  have un := inv_le_one_of_one_le₀ (one_le_pow₀ one (n := Q))
  have sn (i x) := (small i x).trans un
  refine ⟨v,?_⟩
  intro term
  refine ⟨history S unit hd N sn v planes hq hr fuel Z T,fun x => ?_⟩
  obtain ⟨z,hz⟩ := sharedError hd (atKey X x) (atKey N x) (atInt Z x) (atInt T x)
    g r h M cut H W Q (F*b) (l+D*n) (1+e+R) _ (by positivity) un (fun i => split i _) (fun i => grid i _)
    (fun i => small i _) fuel (v x) (hv x)
    (fun t q dis p => (planes t q dis p).mass hd card supply x)
  have cap₀ : 0 ≤ cap D b W n g := by unfold cap; positivity
  have target := pay hd hm den over amp (show F = _ from rfl) err
  have identity : (D : ℝ)^upper M g n H * cap D b W n g * loss D H W n (F*b) =
      gain D H W n (upper M g n H) (cap D b W n g) * ((D : ℝ)^(F*b))⁻¹ := by
    unfold gain loss
    ring
  change |_ - ((D : ℝ)^M * z + S.whole hd Q g (v x) (atKey N x) (atInt Z x) (atInt T x))| ≤
    ((survivors (Fin b) M Q).card : ℝ) * ((2+2*(g:ℝ))^b * (1+(((F*b)^n : ℕ) : ℝ))^(g+1) *
      (max _ ((D : ℝ)^upper M g n H * cap D b W n g * loss D H W n (F*b)))) at hz
  rw [identity] at hz
  have final := hz.trans ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right fit
    (le_max_of_le_left (by positivity))).trans target) (Nat.cast_nonneg _)).trans
    (final_error hd hq hm charge))
  obtain ⟨k,hk⟩ := even
  refine ⟨(k : ℤ)^M*z,?_⟩
  have lattice : (D : ℝ)^M * z = (2 : ℝ)^M * (((k : ℤ)^M*z : ℤ) : ℝ) := by
    rw [hk]
    push_cast
    rw [mul_pow,mul_assoc]
  rw [lattice] at final
  unfold paths term
  rw [S.replay_all]
  exact final

#print axioms tail_rows
end ATG.Shared.Budgeted
