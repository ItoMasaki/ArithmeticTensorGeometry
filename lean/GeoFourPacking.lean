import PartitionMixedWords
import GeoWordCost
import GeoThreeTarget
import GeoGrowth

/-! A connected packing in a four-site target gives a price obstruction
for any supply menu. Only the supply costs are averaged over cuts. The
packing pays the same number of bits across every cut of every word. -/
noncomputable section
namespace ATG
open ATG.ModOrder ATG.Precision ATG.Partition Finset Filter Real
open scoped Classical

variable {A I J : Type} {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k m n p q K b d : ℕ}

/-- Repeat a fixed packing independently in each block. -/
theorem Partition.Packing.mul (pack : Packing T t p) (n : ℕ) :
    Packing T (fun a => t a * n) (p*n) := by
  obtain ⟨alloc,cover⟩ := pack
  refine ⟨fun a i => let z : Fin (t a) × Fin n := finProdFinEquiv.symm i
                     (alloc a z.1).map fun j => finProdFinEquiv (j,z.2),?_⟩
  intro bit L hL
  obtain ⟨⟨j,u⟩,rfl⟩ := (finProdFinEquiv (m := p) (n := n)).surjective bit
  obtain ⟨a,ha,i,hi⟩ := cover j L hL
  exact ⟨a,ha,finProdFinEquiv (i,u),by simp [hi]⟩

namespace Geo
variable [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]

/-- A single precision bound suffices after adding all branch words.
The two powers and the two support families may be different. -/
theorem four_packing_price [Fintype J] {P : Cuts (Fin 4)} (hp : 0 < width P.w univ)
    (f : Maps (Axis (target T t).axis m) (Axis (supply S x k).axis n) J)
    (bound : Bounded K f) (size : Fintype.card (Key (Axis (supply S x k).axis n)) ≤ 2^b)
    (acc : Accuracy q (power (target T t).entries m) (run f (power (supply S x k).entries n)))
    (pack : Packing T (fun a => t a * m) p) (tiny : 4*p < q) :
    (2:ℝ)^p ≤ (↑(2*(4*K+b) + 3*p + 1 : ℕ) : ℝ) * ((Fintype.card J : ℝ) *
      ((2:ℝ)^(P.quoteSupply S x k / width P.w univ))^n) := by
  obtain ⟨L,pos,cost⟩ := P.word_cost hp T S t x k 0 n
  simp only [pow_zero,one_mul] at cost
  let M w := if L w ∈ cuts then L w else (L w)ᶜ
  have mem (w) : M w ∈ cuts := by
    unfold M
    split
    · assumption
    · exact ((classify _).mp (P.full_cross (pos w) rfl)).resolve_left (by assumption)
  have same (w) (s) : Cross (M w) s ↔ Cross (L w) s := by
    unfold M
    split
    · rfl
    · exact cross_compl _ _
  have lower := Partition.mixed_word_lower S x k n T t m M mem f bound size acc pack tiny
  have realLower := Nat.cast_le (α := ℝ) |>.mpr lower
  rw [mul_comm _ (2*(4*K+b) + 3*p + 1),Nat.cast_mul,Nat.cast_mul] at realLower
  simp only [Nat.cast_sum,Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,same] at realLower
  exact realLower.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

/-- Packing p bits in d copies gives a rate p/d, even when those bits
cannot be routed in independent copies. -/
theorem four_packing_quote_mul (P : Cuts (Fin 4)) (hd : 0 < d)
    (pack : Packing T (fun a => t a * d) p) (rel : target T t ≤ supply S x k) :
    width P.w univ * (p : ℝ) ≤ (d : ℝ) * P.quoteSupply S x k := by
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with zero|hp
  · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  let B := (supply S x k).axis
  let b := ∑ i, Fintype.card (B i)
  have h : (2:ℝ)^p ≤ ((2:ℝ)^(P.quoteSupply S x k / width P.w univ))^d := by
    apply growth_real (by positivity)
    intro r hr
    obtain ⟨K,tests⟩ := rel.2.2 (r*d) (Nat.mul_pos hr hd) (4*p+1) (by omega)
    have big : Tendsto (fun n : ℕ => d*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hd) tendsto_id
    refine ⟨2*((4*K+b)*d) + 3*p,?_⟩
    filter_upwards [big.eventually tests,eventually_gt_atTop 0] with n test hn
    obtain ⟨J,inst,f,count,bound,acc⟩ := test
    have tiny : 4*(p*n) < (4*p+1)*(d*n) := by
      have step := Nat.mul_le_mul_left (4*p+1) (Nat.le_mul_of_pos_left n hd)
      rw [add_mul,one_mul,mul_assoc] at step
      omega
    have slots : Packing T (fun a => t a * (d*n)) (p*n) := by
      simpa only [mul_assoc] using pack.mul n
    have price := four_packing_price hp f bound (key_size B (d*n)) acc slots tiny
    refine ⟨Fintype.card J,?_,?_⟩
    · apply (Nat.pow_le_pow_iff_left hd.ne').mp
      rw [← pow_mul,← pow_mul,mul_comm n d]
      exact count
    rw [← pow_mul,← pow_mul]
    refine price.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
    change 2*(4*(K*(d*n)) + b*(d*n)) + 3*(p*n) + 1 ≤ 4*(2 + (2*((4*K+b)*d) + 3*p)*n)
    rw [add_mul, mul_assoc 2, mul_assoc _ d n, add_mul, mul_assoc 4, mul_assoc 3]
    omega
  rw [← rpow_natCast,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2),div_mul_eq_mul_div,
    le_div_iff₀ hp] at h
  rwa [mul_comm,mul_comm (d:ℝ)]

theorem four_packing_quote (P : Cuts (Fin 4)) (pack : Packing T t p)
    (rel : target T t ≤ supply S x k) :
    width P.w univ * (p : ℝ) ≤ P.quoteSupply S x k := by
  simpa using four_packing_quote_mul P (d := 1) (by decide) (by simpa using pack) rel

theorem four_min_quote (P : Cuts (Fin 4)) (rel : target T t ≤ supply S x k) :
    width P.w univ * (minBits T t : ℝ) ≤ 3 * P.quoteSupply S x k := by
  have pack := packing_power_min T t 3 (p := minBits T t) (by omega)
  simpa using four_packing_quote_mul P (by decide) pack rel

#print axioms Partition.Packing.mul
#print axioms four_packing_price
#print axioms four_packing_quote_mul
#print axioms four_packing_quote
#print axioms four_min_quote
end Geo
end ATG
