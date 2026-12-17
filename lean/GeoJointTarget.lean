import GeoJointDuality
import GeoJointScale
import GeoFourTarget
import GeoHilbert

/-! One simultaneous test for all seven four-site directions.
The order of quantifiers matters. The branch distribution can depend
on the comparison and must work for every cut of that comparison. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Partition Finset

variable {B I : Type} [Fintype B] [Fintype I] [Nonempty I]
    {T : B → Finset (Fin 4)} {t : B → ℕ} {S : I → Finset (Fin 4)} {x : I → ℕ}
    {k : ℕ} {p : I → ℝ} {b : ℝ}

private theorem zero_quote (P : Cuts (Fin 4)) (h : width P.w univ = 0) :
    P.quoteSupply S x k - (∑ a, (t a : ℝ) * width P.w (T a)) = 0 := by
  simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total h]

/-- A common row margin gives a uniform price estimate, including
negative margins and configurations of zero width. -/
theorem four_joint_bound (P : Cuts (Fin 4)) (hp : p ∈ stdSimplex ℝ I)
    (rows : ∀ j, b ≤ rowSurplus (cutPayoff cuts T t S x k) p j) :
    width P.w univ * b ≤ P.quoteSupply S x k - ∑ a, (t a : ℝ) * width P.w (T a) := by
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with h|h
  · rw [zero_quote P h.symm,← h,zero_mul]
  obtain ⟨q,hq,w⟩ := normalize_joint P h
  rw [joint_margin_eq cuts hq P h w]
  exact mul_le_mul_of_nonneg_left (joint_lower _ hq hp rows) h.le

/-- A cut mixture is realized by an actual measure of total width one.
In particular, a strictly negative margin supplies a price violation. -/
theorem joint_unit_price {q : ↥cuts → ℝ} (hq : q ∈ stdSimplex ℝ (↥cuts))
    (T : B → Finset (Fin 4)) (t : B → ℕ) (S : I → Finset (Fin 4)) (x : I → ℕ) (k : ℕ) :
    ∃ P : Cuts (Fin 4), width P.w univ = 1 ∧
      P.quoteSupply S x k - (∑ a, (t a : ℝ) * width P.w (T a)) =
        jointMargin (cutPayoff cuts T t S x k) q := by
  obtain ⟨P,scale,w,_⟩ := realize_joint (Subset.refl cuts) hq
  have eq := joint_margin_eq cuts hq P (by rw [scale]; norm_num)
    (fun s => by rw [scale,one_mul,w]) T t S x k
  exact ⟨P,scale,by simpa only [scale,one_mul] using eq⟩

/-- The best possible lower margin over all normalized cut measures
is attained on both sides of the finite entropy optimization. -/
theorem four_joint_optimum (T : B → Finset (Fin 4)) (t : B → ℕ)
    (S : I → Finset (Fin 4)) (x : I → ℕ) (k : ℕ) :
    ∃ (P : Cuts (Fin 4)) (p : I → ℝ) (m : ℝ),
      width P.w univ = 1 ∧ p ∈ stdSimplex ℝ I ∧
      P.quoteSupply S x k - (∑ a, (t a : ℝ) * width P.w (T a)) = m ∧
      (∀ j, m ≤ rowSurplus (cutPayoff cuts T t S x k) p j) ∧
      (∀ Q : Cuts (Fin 4), width Q.w univ * m ≤
        Q.quoteSupply S x k - ∑ a, (t a : ℝ) * width Q.w (T a)) ∧
      ∀ u ∈ stdSimplex ℝ I, ∃ j, rowSurplus (cutPayoff cuts T t S x k) u j ≤ m := by
  letI : Nonempty (↥cuts) := ⟨⟨{0},by decide⟩⟩
  obtain ⟨q,hq,p,hp,_,rows,_,upper⟩ := joint_saddle (cutPayoff cuts T t S x k)
  obtain ⟨P,scale,eq⟩ := joint_unit_price hq T t S x k
  exact ⟨P,p,_,scale,hp,eq,rows,fun Q => four_joint_bound Q hp rows,upper⟩

theorem four_joint_threshold_iff :
    (∀ P : Cuts (Fin 4), width P.w univ * b ≤
      P.quoteSupply S x k - ∑ a, (t a : ℝ) * width P.w (T a)) ↔
      ∃ p ∈ stdSimplex ℝ I, ∀ j, b ≤ rowSurplus (cutPayoff cuts T t S x k) p j := by
  constructor
  · intro all
    obtain ⟨P,p,m,scale,hp,eq,rows,_⟩ := four_joint_optimum T t S x k
    have le := all P
    rw [scale,one_mul,eq] at le
    exact ⟨p,hp,fun j => le.trans (rows j)⟩
  rintro ⟨p,hp,rows⟩ P
  exact four_joint_bound P hp rows

/-- The seven inequalities characterize a fixed menu comparison's
price bound over all nonnegative cut measures. -/
theorem four_joint_iff :
    (∀ P : Cuts (Fin 4), ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k) ↔
      ∃ p, JointCover (cutPayoff cuts T t S x k) p := by
  simpa only [mul_zero,sub_nonneg,JointCover] using
    (four_joint_threshold_iff (T := T) (t := t) (S := S) (x := x) (k := k) (b := 0))

theorem four_joint_target_iff [DecidableEq I] (S : I → Finset (Fin 4)) :
    (∀ P : Cuts (Fin 4), P.TargetTest S) ↔
      ∀ t x k, target S t ≤ supply S x k → ∃ p, JointCover (cutPayoff cuts S t S x k) p := by
  exact ⟨fun h t x k rel => four_joint_iff.mp (fun P => h P t x k rel),
    fun h P t x k rel => four_joint_iff.mpr (h t x k rel) P⟩

/-- With a joint certificate, every real inner product placement
satisfies the same estimate with its own total width. -/
theorem four_hilbert_joint_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : Fin 4 → E) (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (hp : p ∈ stdSimplex ℝ I) (rows : ∀ j, b ≤ rowSurplus (cutPayoff cuts T t S x k) p j) :
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) y + hilbertWidth univ univ_nonempty y * b ≤
      sumPrice (fun i => hilbertWidth (S i) (hs i) y) x (hilbertWidth univ univ_nonempty y) +
        (k : ℝ) * hilbertWidth univ univ_nonempty y := by
  obtain ⟨P,w,_⟩ := hilbert_cuts y
  simp only [← w]
  rw [add_comm]
  exact (le_sub_iff_add_le.mp (four_joint_bound P hp rows))

#print axioms four_joint_bound
#print axioms joint_unit_price
#print axioms four_joint_optimum
#print axioms four_joint_threshold_iff
#print axioms four_joint_iff
#print axioms four_joint_target_iff
#print axioms four_hilbert_joint_bound
end ATG.Geo
