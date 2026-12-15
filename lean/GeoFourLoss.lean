import GeoFourProjection
import GeoFourSpan
import GeoFourRank
import GeoFourFactor
import GeoFourEnergy
import GeoFourMinor
import GeoSiteBits

/-! A weighted partition bound for the four singleton directions and
one balanced cut. Eliminate the singleton terms simultaneously. The
remaining exact projected tensor has small rank across the fixed cut.
The identity minors are disjoint, so their rank deficits are additive. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Slices ATG.Partition Finset
open scoped Classical

variable {A : Fin 4 → Type} [∀ i, Fintype (A i)] {J : Type} [Fintype J]
    {P : J → Finset (Fin 4)} {h b q : ℕ} {X Y : Tensor A}

/-- One common loss factor for the four projected axes and the
matrix of ternary tests. The bound on the key size is 2^b. -/
def fourLoss (h b : ℕ) : ℕ := 2*(h+b)+b+1

private theorem projected_rank (L : Finset (Fin 4))
    (ok : ∀ j, P j = L ∨ ∃ i, P j = {i}) (dec : BoundedPartition Y P h)
    (size : Fintype.card (Key A) ≤ 2^b) (z : Key A)
    (iso : Isotropic (fun x => (X x : ℝ))) (hx : ∀ x, Height 0 (X x))
    (acc : Accuracy q X Y) (tiny : b+b < q) :
    ∃ Z : Key A → ℝ,
      mass ((fun x => (X x : ℝ)) - Z) ≤ mass (fun x => (X x : ℝ)) *
        ∑ i, (↑(Fintype.card {j // P j = {i}} * fourLoss h b) : ℝ) / Fintype.card (A i) ∧
      ∀ (D : Type) [Fintype D] (y : D → Key A),
        (Matrix.of fun i j => Z (mix L (y i) (y j))).rank ≤
          Fintype.card {j // P j = L} * fourLoss h b := by
  obtain ⟨s,hs,factor⟩ := four_contract_factor L ok dec size ⟨z⟩
  obtain ⟨u,mem,near⟩ := project_near iso (fun i => smallVectors (s i))
  refine ⟨fun x => contract (fun a => (X a : ℝ)) (fun i => u i (x i)),?_,?_⟩
  · refine near.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (mass_nonneg _))
    have inj : Function.Injective (Function.update z i) := by
      intro x y e
      simpa using congrFun e i
    have bits := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
      ((Fintype.card_le_of_injective _ inj).trans size)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((smallCodim_le_bits (s i) h (hs i)).trans
        (Nat.mul_le_mul_left _ (by unfold fourLoss; omega)))) (Nat.cast_nonneg _)
  · obtain ⟨U,_,v,rows,small,ann,span⟩ := four_contract_span s X L
    obtain ⟨f,g,hf,eq⟩ := factor v v small small ann ann
    let w (a c : U) := mix (A := fun i => A i → ℤ) L (v a) (v c)
    have ternary (a c : U) (i : Fin 4) : Ternary (w a c i) := by
      by_cases hi : i ∈ L <;> simp [w,mix,hi,small]
    have rank := four_contract_rank hx size (rows.trans size) acc tiny w ternary f g hf eq
    intro D _ y
    let r (a : D) (i : Fin 4) := u i (y a i)
    have same (a c : D) : (fun i => u i (mix L (y a) (y c) i)) =
        mix (A := fun i => A i → ℝ) L (r a) (r c) := by
      funext i
      by_cases hi : i ∈ L <;> simp [r,mix,hi]
    simp only [same]
    exact (span D r (fun _ _ => mem _ _)).trans rank

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

omit [DecidableEq I] in
private theorem site_bits (T : I → Finset (Fin 4)) (t : I → ℕ) (i : Fin 4) :
    siteDim T (fun a => 2^t a) i = 2^cutBits T t {i} := by
  rw [siteDim,cutBits,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun a _ => by by_cases hit : Cross {i} (T a) <;> simp [hit]

/-- Each direction pays for the labels it actually separates. Internal
labels, including those entirely on one side of the balanced cut,
are allowed. Only the total sum must satisfy the mixed-error test. -/
theorem four_weighted_lower (T : I → Finset (Fin 4)) (t : I → ℕ)
    (L : Finset (Fin 4))
    (ok : ∀ j, P j = L ∨ ∃ i, P j = {i}) {V : Tensor (Axis (target T t).axis m)}
    (dec : BoundedPartition V P h) (acc : Accuracy q (power (target T t).entries m) V)
    (bits : 4*((∑ a, t a)*m) ≤ b) (tiny : b+b < q) :
    1 ≤ (↑(Fintype.card {j // P j = L} * fourLoss h b) : ℝ) / ((2:ℝ)^cutBits T t L)^m +
      ∑ i, (↑(Fintype.card {j // P j = {i}} * fourLoss h b) : ℝ) /
        ((2:ℝ)^cutBits T t {i})^m := by
  let B := Axis (target (core T) t).axis m
  let W := power (target (core T) t).entries m
  obtain ⟨e,he⟩ := pin_embedding T (fun a => 2^t a) (fun _ => by positivity) m
  have pinned : Accuracy q W (fun x : Key B => V (fun i => e i (x i))) := by
    intro x
    unfold W target
    rw [← he x]
    exact acc (fun i => e i (x i))
  have size : Fintype.card (Key B) ≤ 2^b := by
    rw [Fintype.card_pi]
    refine (prod_le_prod' (s := univ) (fun i _ => show Fintype.card (B i) ≤
      2^((∑ a, t a)*m) by rw [show Fintype.card (B i) = _ from
        siteDim_power T (fun a => 2^t a) m i]; exact site_pow_le T t m i)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) bits
  obtain ⟨gram,pos⟩ := labels_gram (core T) (fun a => 2^t a)
    (fun _ => by positivity) (core_shared T)
  obtain ⟨iso,positive⟩ := gram_power gram pos m
  let z : Key B := fun _ _ _ _ => ⟨0,by positivity⟩
  obtain ⟨Z,near,low⟩ := projected_rank L ok (dec.select (fun i => e i)) size z iso
    (labels_height_zero (core T) (fun a => 2^t a) m) pinned tiny
  obtain ⟨H,D,_,_,_,u,card,diag,inj,energy⟩ := four_minors L T t m
  have error := four_energy (X := fun x => (W x : ℝ)) (Z := Z) u
    (fun h i j => by simp [W,diag,apply_ite Rat.cast]) inj (fun h => low D (u h))
  have bound := error.trans near
  change 0 < mass (fun x => (W x : ℝ)) at positive
  change _ ≤ mass (fun x => (W x : ℝ)) * _ at bound
  rw [energy] at bound positive
  have hp : 0 < (Fintype.card H : ℝ) := pos_of_mul_pos_left positive (Nat.cast_nonneg _)
  have dp : 0 < (Fintype.card D : ℝ) := pos_of_mul_pos_right positive (Nat.cast_nonneg _)
  rw [mul_assoc] at bound
  have le := le_of_mul_le_mul_left bound hp
  have norm := (div_le_iff₀' dp).mpr le
  rw [sub_div,div_self dp.ne',sub_le_iff_le_add'] at norm
  simpa only [target,siteDim_power,site_bits,card,Nat.cast_pow,Nat.cast_ofNat] using norm

#print axioms four_weighted_lower
end ATG.Geo
