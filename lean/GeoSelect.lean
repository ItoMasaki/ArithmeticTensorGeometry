import GeoFinite
import GeoMenuSize
import GeoEndpoints

/-! Apply the finite inequality to a product selected inside the
left side of a comparison. The selection is free, and summing out
extra readers costs at most one key-space logarithm in precision. -/
noncomputable section
namespace ATG.Geo.Route
open ATG.ModOrder ATG.Precision Finset

variable {ι I A J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A] [Fintype J]
    {S : I → Finset ι} {T : A → Finset ι} {a b : A → ι}
    {P : Cuts ι} {t : A → ℕ} {x : I → ℕ} {n K k m q H : ℕ}
    {B : ι → Type} {Y : Tensor B}

theorem selected_price (hp : 0 < width P.w univ)
    (ha : ∀ i, a i ∈ T i) (hb : ∀ i, b i ∈ T i) (o : Oriented P T a b)
    (e : ∀ s, (target T t).axis s → B s)
    (select : ∀ u, Y (fun i => e i (u i)) = (target T t).entries u)
    (f : Maps B (Axis (supply S x k).axis n) J)
    (bound : Bounded K f) (size : Fintype.card (Key (Axis (supply S x k).axis n)) ≤ 2^m)
    (acc : Accuracy (Fintype.card ι * H + q) Y (run f (power (supply S x k).entries n)))
    (limit : ∑ j, t j ≤ H) (hq : 2 + H ≤ q) :
    (2:ℝ)^((∑ i, (t i : ℝ) * width P.w (T i)) / width P.w univ) ≤
      (↑(4*(2+2*(Fintype.card ι*(K+H)+m)) : ℕ) : ℝ) * ((Fintype.card J : ℝ) *
        ((2:ℝ)^(P.quoteSupply S x k / width P.w univ))^n) := by
  let V := fun i => ({a i,b i} : Finset ι)
  have sub : ∀ i, V i ⊆ T i := by
    intro i u hu
    rcases mem_insert.mp hu with rfl|h
    · exact ha i
    · rw [mem_singleton.mp h]
      exact hb i
  obtain ⟨g,hg,ge⟩ := labels_subset_maps (fun i => 2^t i) sub (fun i => by simp [V])
  let B' := Axis (supply S x k).axis n
  let Z := power (supply S x k).entries n
  let f' : Maps (target T t).axis B' J := fun i j u => f i j (e i u)
  have sel : Accuracy (Fintype.card ι * H + q) (target T t).entries (run f' Z) := by
    intro u
    rw [← select]
    exact acc _
  obtain ⟨axis,keys⟩ := target_size T t
  have small : Fintype.card (Key (target T t).axis) ≤ 2^(Fintype.card ι * H) :=
    keys.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ limit))
  have exact' : run g (target T t).entries = (target V t).entries := ge
  have one : Accuracy q (target V t).entries (run (compose g f') Z) := by
    rw [run_compose,← exact']
    apply Accuracy.run_map hg (show Fintype.card Unit ≤ 2^0 by simp) small
    simpa only [mul_zero,zero_add] using sel
  have bf : Bounded K f' := fun i j u y => bound i j (e i u) y
  have bg : Bounded (K+H) (compose g f') := by
    simpa only [zero_add] using hg.compose_maps bf
      (fun i => (axis i).trans (Nat.pow_le_pow_right (by decide) limit))
  let F : Maps (Axis (PairAxis a b t) 1) B' (Unit × J) :=
    fun i j u => compose g f' i j (u 0)
  have bf' : Bounded (K+H) F := fun i j u y => bg i j (u 0) y
  have one' : Accuracy q (power (target V t).entries 1) (run F Z) := by
    intro u
    rw [power,Fintype.prod_unique]
    exact one (fun i => u i 0)
  have tiny : 4 * (2^(∑ i, t i))^1 ≤ 2^q := by
    rw [pow_one,show 4 = (2:ℕ)^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have le := finite_price hp ha hb o F bf' size one' (by omega) tiny
  simpa only [pow_one,Fintype.card_prod,Fintype.card_unit,one_mul] using le

#print axioms selected_price
end ATG.Geo.Route
