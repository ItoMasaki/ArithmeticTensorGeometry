import LiftTailDepth
import LiftTailPower

/-! The precision multiplier is fixed before the block, its comparison
maps, the lattice denominator and the depth. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift ATG.Radix Finset Filter

/-- d and e bound the target and supply log dimensions, J the log
supply magnitude, H the modulus and denominator budgets, C the accuracy. -/
def precision (r d e J H C : ℕ) : ℕ :=
  (H+H+2+(1+e+J)+(C+(H+3)+(d+1)))*(16*r*d)

theorem precision_pos {r d e J H C : ℕ} (hr : 0 < r) (hp : 0 < d) :
    0 < precision r d e J H C := by unfold precision; positivity

theorem rates {r d e J H C n b q : ℕ} (hr : 0 < r) (hp : 0 < d)
    (hn : 1 ≤ n) (prec : precision r d e J H C*n ≤ q) :
    16*r*d*(H*n) ≤ q ∧
    (H*n+H*n+2+(1+e*n+J*n)+(C*n+(H+3)*n+(d*n+1)))*b ≤ q*(b/(16*r*d)+1) := by
  let p := 16*r*d
  let β := H+H+2+(1+e+J)+(C+(H+3)+(d+1))
  change β*p*n ≤ q at prec
  constructor
  · rw [← mul_assoc,mul_comm (16*r*d) H]
    exact (Nat.mul_le_mul_right n (Nat.mul_le_mul_right p (show H ≤ β by unfold β; omega))).trans prec
  have pos : 0 < p := by unfold p; positivity
  have le : H*n+H*n+2+(1+e*n+J*n)+(C*n+(H+3)*n+(d*n+1)) ≤ β*n := by
    unfold β
    nlinarith only [hn]
  exact (Nat.mul_le_mul_right b le).trans
    ((cutoff_rate (b := b) (n := n) pos (le_refl (β*p))).trans (Nat.mul_le_mul_right _ prec))

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike K]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {Y : Tensor B} {D r d e J n : ℕ}

theorem uniform_precision (hd : 2 ≤ D) (even : 2 ∣ D) (unit : ∃ y, Y y = 1)
    (integral : ∀ z, ∃ y : ℤ, Y z = y)
    (dim : Fintype.card (Key A)+1 ≤ 2^d)
    (card : Fintype.card (Key B) ≤ D^e) (supply : ∀ z, |(Y z : ℝ)| ≤ (D : ℝ)^J)
    (hr : 0 < r) (hp : 0 < d) (hn : 24*r ≤ n)
    (X : Key (Axis A n) → ℝ)
    (comparison : ConstantCopies (power Y n) (fun x => (X x : K)))
    (H : ℕ) :
    ∃ L : ℕ, ∀ C : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (g : ℕ) (N : Key (Axis A n) → ℝ)
      (Z T : Key (Axis A n) → ℤ) (w h M q : ℕ),
      (∀ x, (Z x : ℝ) = X x + N x) →
      (∀ x, ∃ z : ℤ, (D : ℝ)^h * X x = z) →
      (∀ x, |N x| ≤ ((D : ℝ)^q)⁻¹) →
      M ≤ H*n*b → b ≤ g*w → h*(w-1) ≤ H*n*b → precision r d e J H C*n ≤ q →
      ∃ (a : ℕ) (V : Slots b g (H*n) → Out (Axis A n) b → ℝ), a^(4*r) ≤ 2^(n*b) ∧
        (∀ j, Rep (power (power Y n) b) (V j) a (L*b)) ∧
        ∀ x, ∃ z : ℤ,
          |powK (fun u => (Z u : ℝ) + (D : ℝ)^q * T u) b x -
            ((2 : ℝ)^M * z + ∑ j, V j x)| ≤ ((D : ℝ)^(C*n*b))⁻¹ := by
  have pos : 0 < n := by omega
  obtain ⟨u,i,c,s⟩ := power_supply unit integral card supply n
  have target := axis_card dim pos
  have size := (Nat.le_succ _).trans (target.trans (Nat.pow_le_pow_left hd _))
  obtain ⟨L,run⟩ := all_depths hd even u i X comparison (H*n) ((H+3)*n) (d*n) (e*n) (J*n)
    (charge_rate hd pos) size c s
  refine ⟨L,fun C => ?_⟩
  filter_upwards [run (C*n)] with b plan
  intro g N Z T w h M q split grid noise hm fuel den prec
  have hq := lt_of_lt_of_le (Nat.mul_pos (precision_pos hr hp) pos) prec
  obtain ⟨high,low⟩ := rates (b := b) hr hp pos prec
  obtain ⟨V,rep,err⟩ := plan g N Z T w h M (b/(16*r*d)) q split grid noise hq hm fuel den low
  exact ⟨_,V,copy_gate hn target hm high,rep,err⟩

#print axioms uniform_precision
end ATG.Shared.Budgeted
