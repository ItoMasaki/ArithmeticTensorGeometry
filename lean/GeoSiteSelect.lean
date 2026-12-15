import GeoSitePrice

/-! A selected product of labels can be used at power one in the
singleton-cut inequality. Precomposing each component with the selection
only reads an existing row. It preserves the height and the accuracy. -/
noncomputable section
namespace ATG.Geo.Cuts
open ATG.ModOrder ATG.Precision Finset

variable {ι A I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I] [Fintype J]
    {P : Cuts ι} {T : A → Finset ι} {S : I → Finset ι}
    {t : A → ℕ} {x : I → ℕ} {k n K b q H : ℕ}
    {B : ι → Type} {Y : Tensor B}

theorem site_selected_price (single : P.SingletonCuts) (hp : 0 < width P.w univ)
    (e : ∀ i, (target T t).axis i → B i)
    (select : ∀ u, Y (fun i => e i (u i)) = (target T t).entries u)
    (f : Maps B (Axis (supply S x k).axis n) J)
    (bound : Bounded K f)
    (size : ∀ i, Fintype.card (Axis (supply S x k).axis n i) ≤ 2^b)
    (acc : Accuracy q Y (run f (power (supply S x k).entries n)))
    (limit : ∑ a, t a ≤ H) (tiny : Fintype.card ι * H < q) :
    (2:ℝ)^((∑ a, (t a : ℝ) * width P.w (T a)) / width P.w univ) ≤
      (↑(2*(K+b) + H + 1 : ℕ) : ℝ) * ((Fintype.card J : ℝ) *
        ((2:ℝ)^(P.quoteSupply S x k / width P.w univ))^n) := by
  let F : Maps (Axis (target T t).axis 1) (Axis (supply S x k).axis n) J :=
    fun i j u => f i j (e i (u 0))
  have hF : Bounded K F := fun i j u y => bound i j (e i (u 0)) y
  have one : Accuracy q (power (target T t).entries 1)
      (run F (power (supply S x k).entries n)) := by
    intro u
    rw [power,Fintype.prod_unique,← select]
    exact acc _
  have precision : Fintype.card ι * ((∑ a, t a)*1) < q := by
    rw [mul_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ limit) tiny
  have price := site_finite_price single hp F hF size one (site_precision T t precision)
  rw [pow_one,mul_one] at price
  exact price.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega)) (by positivity))

#print axioms site_selected_price
end ATG.Geo.Cuts
