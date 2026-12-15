import GeoPower
import GeoFactor
import LiftObstruction
import LiftFullGrowth

/-! The robust identity estimate survives arbitrary finite cuts.
The factorization loses only a linear number of denominator bits. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Lift Filter Finset

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [Fintype α] [Fintype β] {X Y : Based ι} {L : Finset ι}

theorem compare (Z : Minor L X.entries α) (W : Blocks L Y.entries β)
    (rel : X ≤ Y) : Fintype.card α ≤ Fintype.card β := by
  classical
  cases isEmpty_or_nonempty α with
  | inl he => simp
  | inr ne =>
    change Rel X.entries Y.entries at rel
    let d := Fintype.card α
    let m := ∑ i, Fintype.card (Y.axis i)
    apply Full.growth_copies
    intro r hr
    obtain ⟨K,tests⟩ := rel.2.2 r hr (2+d) (by omega)
    refine ⟨2*(Fintype.card ι*K+m),?_⟩
    filter_upwards [tests,eventually_gt_atTop 0] with n test hn
    obtain ⟨J,inst,f,count,bound,acc⟩ := test
    obtain ⟨F,G,hf,hg,eq⟩ := factor (Z.words n) (W.words n) f bound (key_size Y.axis n)
    have near (u v : Fin n → α) :
        Close ((2+d)*n) (if u = v then 1 else 0) (∑ p, F u p * G v p) := by
      rw [← eq,← (Z.words n).entry]
      exact acc _
    have tiny : 4*Fintype.card (Fin n → α) ≤ 2^((2+d)*n) := by
      rw [Fintype.card_fun,Fintype.card_fin,add_mul,pow_add,pow_mul 2 d n]
      exact Nat.mul_le_mul (show 4 ≤ 2^(2*n) from Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*n by omega)) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    have size := Pair.factor_bound (Nat.mul_pos (by omega) hn) tiny F G hf hg near
    simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at size
    refine ⟨Fintype.card J,count,?_⟩
    rw [mul_assoc 2,add_mul,mul_assoc (Fintype.card ι),two_mul]
    exact size

#print axioms compare
end ATG.Geo
