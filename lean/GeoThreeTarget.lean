import GeoSitePrice
import GeoStar
import GeoGrowth

/-! On at most three sites every proper cut has a singleton side.
No orientation of the demands, common reader, or restrictions on
the subsets are needed. The supply menu can differ from the demand. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Filter Real

variable {ι I A : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem Cuts.width_of_zero_total {P : Cuts ι} (zero : width P.w univ = 0)
    (s : Finset ι) : width P.w s = 0 :=
  le_antisymm ((width_mono _ P.nn (subset_univ s)).trans_eq zero) (width_nonneg _ P.nn s)

theorem three_singleton_cuts (P : Cuts ι) (small : Fintype.card ι ≤ 3) :
    P.SingletonCuts := by
  intro L pos
  obtain ⟨⟨i,_,hi⟩,j,_,hj⟩ := P.full_cross pos rfl
  have left : 0 < L.card := card_pos.mpr ⟨i,hi⟩
  have right : 0 < Lᶜ.card := card_pos.mpr ⟨j,mem_compl.mpr hj⟩
  have either : L.card = 1 ∨ Lᶜ.card = 1 := by
    rw [card_compl] at right ⊢
    omega
  rcases either with one|one
  · obtain ⟨p,rfl⟩ := card_eq_one.mp one
    exact ⟨p,fun _ => Iff.rfl⟩
  · obtain ⟨p,hp⟩ := card_eq_one.mp one
    exact ⟨p,fun s => by rw [← hp,cross_compl]⟩

variable [Nonempty ι] [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A]
    {P : Cuts ι} {T : A → Finset ι} {S : I → Finset ι}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ}

/-- The precision rate is fixed before the height constant is supplied
by the comparison. At zero scale every support has width zero. -/
theorem singleton_quote (single : P.SingletonCuts) (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k := by
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with zero|hp
  · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  let D := ∑ a, t a
  let B := (supply S x k).axis
  let b := ∑ i, Fintype.card (B i)
  apply (div_le_div_iff_of_pos_right hp).mp
  apply (rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
  apply growth_real (by positivity)
  intro r hr
  obtain ⟨K,tests⟩ := rel.2.2 r hr (Fintype.card ι * D + 1) (by omega)
  refine ⟨2*(K+b) + D,?_⟩
  filter_upwards [tests,eventually_gt_atTop 0] with n test hn
  obtain ⟨J,inst,f,count,bound,acc⟩ := test
  have tiny : Fintype.card ι * (D*n) < (Fintype.card ι * D + 1)*n := by
    rw [add_mul,one_mul,mul_assoc]
    omega
  have price := Cuts.site_finite_price single hp f bound (axis_size B n) acc
    (site_precision T t tiny)
  refine ⟨Fintype.card J,count,price.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ?_) (by positivity))⟩
  change 2*(K*n + b*n) + D*n + 1 ≤ 4*(2 + (2*(K+b) + D)*n)
  rw [add_mul,mul_assoc 2,add_mul]
  omega

theorem three_quote (P : Cuts ι) (small : Fintype.card ι ≤ 3)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k :=
  singleton_quote (three_singleton_cuts P small) rel

variable [DecidableEq I]

/-- The full prescribed-scale target test, including repeated, empty,
singleton and zero-width supports, and every selector size. -/
theorem three_target (P : Cuts ι) (S : I → Finset ι) (small : Fintype.card ι ≤ 3) :
    P.TargetTest S :=
  fun _ _ _ rel => three_quote P small rel

theorem three_flat_iff_supply (P : Cuts ι) (S : I → Finset ι)
    (small : Fintype.card ι ≤ 3) (hp : 0 < width P.w univ) :
    (∃ F : Flat S (fun i => width P.w (S i)) (width P.w univ), F.scale = width P.w univ) ↔
      P.SupplyTest S := by
  rw [Cuts.flat_iff hp,and_iff_right (three_target P S small)]

#print axioms three_singleton_cuts
#print axioms singleton_quote
#print axioms three_quote
#print axioms three_target
#print axioms three_flat_iff_supply
end ATG.Geo
