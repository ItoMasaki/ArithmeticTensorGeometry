import GeoExtract
import GeoSelect
import GeoTypes
import GeoGrowth

/-! A large type class of the demand carries both its data and a
shared tag. Extract it once per witness length. The polynomial number
of types and the rounding down to a binary tag disappear in the rate. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Filter Real

variable {ι I A : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A] [Nonempty A]
    {T : A → Finset ι} {S : I → Finset ι} {P : Cuts ι}

theorem supply_quote (hp : 0 < width P.w univ)
    (orient : ∀ (n : ℕ) (w : Fin n → A), ∃ a b : Option (Fin n) → ι,
      (∀ i, a i ∈ menu T w i) ∧ (∀ i, b i ∈ menu T w i) ∧ Oriented P (menu T w) a b)
    {t : A → ℕ} {x : I → ℕ} {j k : ℕ} (rel : supply T t j ≤ supply S x k) :
    P.quoteSupply T t j ≤ P.quoteSupply S x k := by
  let p := Fintype.card (Fin (2^j) × A)
  let H := p + ∑ i, t i
  let C := 2 + H
  let B := (supply S x k).axis
  let m := ∑ i, Fintype.card (B i)
  apply (div_le_div_iff_of_pos_right hp).mp
  apply (rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
  apply growth_poly (by positivity) p
  intro r hr
  obtain ⟨K,tests⟩ := rel.2.2 r hr (Fintype.card ι * H + C) (by unfold C; omega)
  refine ⟨2*(Fintype.card ι*(K+H)+m),?_⟩
  filter_upwards [tests,eventually_gt_atTop 0] with n test hn
  obtain ⟨J,inst,f,count,bound,acc⟩ := test
  obtain ⟨w,d,e,ep,dom⟩ := P.dominant hp T t j n
  obtain ⟨a,b,ha,hb,o⟩ := orient n w
  obtain ⟨pick,sel⟩ := extract T t w e ep
  have limit : ∑ i, loads t w d i ≤ H*n := by
    rw [Fintype.sum_option]
    exact loads_bound t w e
  have hq : 2 + H*n ≤ C*n := by unfold C; rw [add_mul 2 H]; omega
  rw [add_mul,mul_assoc (Fintype.card ι)] at acc
  have le := Route.selected_price hp ha hb o pick sel f bound (key_size B n) acc limit hq
  have eq : (∑ i, (loads t w d i : ℝ) * width P.w (menu T w i)) / width P.w univ =
      (d:ℝ) + (∑ i, (t (w i) : ℝ) * width P.w (T (w i))) / width P.w univ := by
    rw [Fintype.sum_option,add_div]
    change (d:ℝ) * width P.w univ / width P.w univ + _ = _
    rw [mul_div_cancel_right₀ _ hp.ne']
    rfl
  rw [eq] at le
  refine ⟨Fintype.card J,count,dom.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  rw [mul_assoc 2,add_mul,mul_assoc (Fintype.card ι),add_mul]
  exact le

omit [Fintype I] [Nonempty I] in
theorem line_menu (z : ι → ℝ) (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (n : ℕ) (w : Fin n → I) : ∃ a b : Option (Fin n) → ι,
      (∀ i, a i ∈ menu S w i) ∧ (∀ i, b i ∈ menu S w i) ∧ Oriented (line z) (menu S w) a b := by
  apply line_oriented
  rintro (_|i)
  · exact univ_nonempty
  · exact hs _

theorem line_supply [DecidableEq I] (z : ι → ℝ) (S : I → Finset ι)
    (hs : ∀ i, (S i).Nonempty) (hp : 0 < width (line z).w univ) :
    (line z).SupplyTest S := by
  intro t j x k rel
  exact supply_quote hp (line_menu z S hs) rel

#print axioms supply_quote
#print axioms line_supply
end ATG.Geo
