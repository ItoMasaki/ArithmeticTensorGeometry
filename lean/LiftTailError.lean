import LiftSharedError
import LiftTailRec

noncomputable section
namespace ATG.Shared.Budgeted
open ATG.Radix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D b : ℕ}

theorem sharedError (hd : 2 ≤ D) (A N : Fin b → ℝ) (Z T : Fin b → ℤ)
    (g r h M cut H W Q m l a : ℕ) (ν : ℝ) (nn : 0 ≤ ν) (unit : ν ≤ 1)
    (split : ∀ i, (Z i : ℝ) = A i + N i)
    (grid : ∀ i, ∃ z : ℤ, (D : ℝ)^h * A i = z)
    (small : ∀ i, |N i| ≤ ν) (fuel : b ≤ g*r)
    (v : Values (Fin b) (ι → Fin m))
    (groups : ∀ t q, PlaneOK ι D H W m ((∏ i ∈ t, -A i) * ∏ i ∈ q, A i) (v t q))
    (mass : ∀ t q, Disjoint t q → ∀ p,
      |(v t q p : ℝ)| ≤ (D : ℝ)^(l+a*(t ∪ q).card)) :
    let S := control ι D M h r cut H m
    let n := Fintype.card ι
    let τ := max ((D : ℝ)^(M+h*(r-1))*(D : ℝ)^(b+l*(g+1)+a*b)*ν^(cut+1))
      ((D : ℝ)^upper M g n H * cap D b W n g * loss D H W n m)
    S.Near (∏ i, ((Z i : ℝ) + (D : ℝ)^Q * T i)) (S.whole hd Q g v N Z T)
      ((survivors (Fin b) M Q).card * ((2+2*(g:ℝ))^b * (1+((m^n : ℕ) : ℝ))^(g+1) * τ)) := by
  intro S n τ
  let B : Budget (Fin b) := ⟨D,M,cut,-((g+1 : ℕ) : ℤ)*(n*m : ℕ),
    upper M g n H,cap D b W n g,N⟩
  unfold PlaneOK at groups
  choose G he hv using groups
  let R : Rules B (ι → Fin m) :=
    ⟨A,Z,h,r,n*m,n*H,1+W*(D : ℝ)^n,ν,loss D H W n m,_,hd,split,grid,small,nn,unit,
      le_add_of_nonneg_right (by positivity),by change 0 ≤ cap D b W n g; unfold cap; positivity,
      by unfold loss; positivity,le_max_left _ ((D : ℝ)^B.hi * B.cap * loss D H W n m),le_max_right _ _,G⟩
  have matchS : Matches R S v := ⟨rfl,rfl,rfl,rfl,rfl,he,hv⟩
  apply S.whole_near hd
  intro t d u _ live hu
  have size : tᶜ.card ≤ b := by simpa using card_le_univ tᶜ
  have bound : |(u : ℝ)| ≤ (D : ℝ)^b := by
    have one : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    refine le_trans ?_ (pow_le_pow_right₀ one (show t.card ≤ b by simpa using card_le_univ t))
    change |u| ≤ (D : ℤ)^t.card at hu
    exact_mod_cast hu
  have room : R.Room (g+1) d u := by
    refine ⟨?_,?_,?_⟩
    · change -((g+1 : ℕ) : ℤ)*(n*m : ℕ) + ((g+1 : ℕ) : ℤ)*(n*m : ℕ) ≤ (d : ℤ)
      rw [neg_mul,neg_add_cancel]
      omega
    · change (d : ℤ) + _ ≤ (M : ℤ) + ((g+1 : ℕ) : ℤ)*(n*H : ℕ)
      have dl : d < M := live
      change (d : ℤ) + ((g+1 : ℕ) : ℤ)*(n*H : ℕ) ≤ _
      omega
    · exact mul_le_mul_of_nonneg_right bound (pow_nonneg (zero_le_one.trans R.one) _)
  have safe : Reserve D l a (b+l*(g+1)+a*b) (g+1) tᶜ.card u :=
    ⟨b,bound,Nat.add_le_add_left (Nat.mul_le_mul_left a size) _⟩
  have ht : 0 ≤ τ := le_max_of_le_left (by have := nn; positivity)
  have res := initial matchS ht (le_max_left _ _) (le_max_right _ _) mass b g _ _ _ size safe fuel room
  rw [Fintype.card_fun,Fintype.card_fin] at res
  exact res

#print axioms sharedError
end ATG.Shared.Budgeted
