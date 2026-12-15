import GeoWordRank

/-! A finite inequality for one modular witness. Its demand and supply
can have different supports and even different tensor powers. -/
noncomputable section
namespace ATG.Geo.Route
open ATG.ModOrder ATG.Precision Finset Real

variable {ι I A J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A] [Fintype J]
    {S : I → Finset ι} {T : A → Finset ι} {a b : A → ι}
    {P : Cuts ι} {t : A → ℕ} {x : I → ℕ} {n K k m q r : ℕ}

theorem finite_price (hp : 0 < width P.w univ)
    (ha : ∀ i, a i ∈ T i) (hb : ∀ i, b i ∈ T i) (o : Oriented P T a b)
    (f : Maps (Axis (PairAxis a b t) r) (Axis (supply S x k).axis n) J)
    (bound : Bounded K f) (size : Fintype.card (Key (Axis (supply S x k).axis n)) ≤ 2^m)
    (acc : Accuracy q (power (target (fun i => {a i,b i}) t).entries r)
      (run f (power (supply S x k).entries n)))
    (hq : 0 < q) (tiny : 4 * (2^(∑ i, t i))^r ≤ 2^q) :
    ((2:ℝ)^((∑ i, (t i : ℝ) * width P.w (T i)) / width P.w univ))^r ≤
      (↑(4*(2+2*(Fintype.card ι*K+m)) : ℕ) : ℝ) * ((Fintype.card J : ℝ) *
        ((2:ℝ)^(P.quoteSupply S x k / width P.w univ))^n) := by
  obtain ⟨L,pos,cost⟩ := P.word_cost hp T S t x k r n
  have rank := word_rank ha hb o L pos f bound size acc hq tiny
  let loss := (∑ i, (t i : ℝ)) - (∑ i, (t i : ℝ) * width P.w (T i)) / width P.w univ
  apply le_of_mul_le_mul_left _ (show 0 < ((2:ℝ)^loss)^r by positivity)
  rw [← mul_pow,← rpow_add (by norm_num : (0:ℝ) < 2),sub_add_cancel,
    ← Nat.cast_sum,rpow_natCast,mul_left_comm _ (↑(_ : ℕ) : ℝ),
    mul_left_comm _ (↑(Fintype.card J) : ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (Fintype.card J))) (by positivity))
  exact_mod_cast rank

#print axioms finite_price
end ATG.Geo.Route
