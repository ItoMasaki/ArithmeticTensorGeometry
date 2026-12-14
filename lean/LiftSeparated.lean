import LiftOrdinary
import LiftMixedError
import LiftMixedCount

/-! Two simultaneous errors with separated rates. The low error beats
every exponential rate in the sum of the block length and the bit size
of the high entries. This hypothesis allows a direct double truncation
even if the denominators are arbitrarily large. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Filter

variable {ι K : Type} [RCLike K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  {Y : Tensor B} {X : Tensor A}

theorem repeat_mixed {n r c G : ℕ} {Z P N : Data K (Axis A n)}
    (unit : ∃ y, Y y = 1) (hr : 0 < r) (hn : 8*r ≤ n)
    (cert : ConstantCopies (power Y n) Z)
    (eq : ∀ u, (power X n u : K) = Z u + N u + P u)
    (integral : ∀ u, ∃ z : ℤ, Z u + N u = z)
    (high : ∀ u, ∃ z : ℤ, P u = (2:K)^(c*mixCutoff (∑ i, Fintype.card (A i)) r*n) * z)
    (hz : ∀ u, ‖Z u‖ ≤ 2^G) (big : ∀ u, ‖P u‖ ≤ 2^G)
    (small : ∀ u, ‖N u‖ ≤ ((2:ℝ)^((c*n+G+2)*mixCutoff (∑ i, Fintype.card (A i)) r))⁻¹) :
    ∃ L, ∀ᶠ b : ℕ in atTop, Presentation X Y r c L (n*b) := by
  let d := ∑ i, Fintype.card (A i)
  let D := mixCutoff d r
  obtain ⟨L,H,batch⟩ := cert.bounded
  refine ⟨G+H*2,?_⟩
  filter_upwards [eventually_ge_atTop (L + Fintype.card ι),
    eventually_ge_atTop 1] with b hb hb'
  have assembled := rep_mix (power_unit unit n) (key_size A n) big
    (fun u => (small u).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
    batch b (b/D)
  apply (Rep.flatten (n := n) (b := b) (A := A) assembled).presentation
    (mix_budget d hr hn hb) (height_budget G H (by omega) hb')
  intro x
  let u (j : Fin b) : Key (Axis A n) := fun i => chunk A n b x i j
  have split : (power X (n*b) x : K) = ∏ j, (Z (u j) + N (u j) + P (u j)) := by
    rw [← power_chunk X n b x, power, Rat.cast_prod]
    exact Finset.prod_congr rfl fun j _ => eq _
  rw [split]
  have rates := mix_rates (c := c) (G := G) (b := b) (n := n) (mixCutoff_pos d hr)
  exact mix_error (Z ∘ u) (P ∘ u) (N ∘ u) (fun j => integral (u j)) (fun j => high (u j))
    (fun j => hz (u j)) (fun j => big (u j)) (fun j => small (u j)) rates.1 rates.2

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {S : I → Finset ι} {O : Spectrum S K}

/-- No bound on the clearing exponent is needed in this case. G can
depend on the index. It measures the magnitudes of both arrays in bits. -/
theorem separated_lift (sc : SpectralComparison O) (t x : I → ℕ)
    (b G : ℕ → ℕ) (Z P N : ∀ m, Data K (Axis (target S t).axis (b m)))
    (grow : Tendsto b atTop atTop)
    (tests : ∀ᶠ m in atTop, ∀ f, O.eval f _ (Z m) <
      O.eval f _ (castData K (supply S x 0)) ^ b m)
    (eq : ∀ᶠ m in atTop, ∀ u, (power (target S t).entries (b m) u : K) =
      Z m u + N m u + P m u)
    (bound : ∀ᶠ m in atTop, ∀ u, ‖Z m u‖ ≤ 2^(G m) ∧ ‖P m u‖ ≤ 2^(G m))
    (high : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, ∃ z : ℤ, P m u = (2:K)^(q*b m)*z)
    (small : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, ‖N m u‖ ≤ ((2:ℝ)^(q*(b m+G m+2)))⁻¹) :
    target S t ≤ supply S x 0 := by
  refine RealBlocks.rel ?_ (target S t).dyadic (supply S x 0).dyadic (target_unit S t)
  intro r hr c hc
  let d := ∑ i, Fintype.card ((target S t).axis i)
  let D := mixCutoff d r
  obtain ⟨m,hm,strict,he,hb,hp,hs⟩ := ((grow.eventually_ge_atTop (8*r)).and
    (tests.and (eq.and (bound.and ((high (c*D)).and (small (c*D))))))).exists
  have hint (u) : ∃ z : ℤ, Z m u + N m u = z := by
    obtain ⟨z,hz⟩ := hp u
    obtain ⟨v,hv⟩ : ∃ v : ℤ, power (target S t).entries (b m) u = v := by
      rcases target_power_bit S t (b m) u with h|h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    refine ⟨v - 2^(c*D*b m)*z,?_⟩
    have e := he u
    rw [hv,hz,Rat.cast_intCast] at e
    push_cast
    exact eq_sub_iff_add_eq.mpr e.symm
  have le : (c*b m+G m+2)*D ≤ c*D*(b m+G m+2) := by
    rw [mul_right_comm c D]
    apply Nat.mul_le_mul_right
    rw [mul_add,mul_add]
    have := Nat.mul_le_mul_right (G m) hc
    nlinarith
  obtain ⟨L,hL⟩ := repeat_mixed (supply_unit S x 0) hr hm
    (sc.copies (t := t) (x := x) strict) he hint hp
    (fun u => (hb u).1) (fun u => (hb u).2)
    (fun u => (hs u).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) le)))
  exact ⟨b m,L,by omega,hL⟩

#print axioms repeat_mixed
#print axioms separated_lift
end ATG.Lift
