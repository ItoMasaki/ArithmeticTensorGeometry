import GeoGaussTarget
import GeoJointWeighted

/-! Recover the weights of all seven cut rows from six distances.
For each geometric profile a single Gibbs distribution attains the
weighted surplus, including the case of zero total width. -/
noncomputable section
namespace ATG.Geo
open ATG.Partition ATG.Precision Finset
open scoped Classical

/-- A singleton subtracts the opposite triangle half-perimeter from
the full width. A balanced cut subtracts the full width from the
half-perimeter of its crossing cycle. -/
def gramMass (D : Fin 4 → Fin 4 → ℝ) (j : ↥cuts) : ℝ :=
  if j.val.card = 1 then gramWidth D - gramPrice D j.valᶜ
  else (∑ i ∈ j.val, ∑ k ∈ j.valᶜ, D i k) / 2 - gramWidth D

theorem gram_mass_eq (P : Cuts (Fin 4)) (full : GramFull P) (j : ↥cuts) :
    gramMass (cutDistance P) j = quadMass P j.val := by
  rw [gramMass,← ((gram_full_width_iff P).mp full).2,← gram_price_eq P full]
  split
  · rename_i h
    obtain ⟨i,hi⟩ := card_eq_one.mp h
    rw [hi]
    have eq (s : Finset (Fin 4)) :
        width P.w s = ∑ L ∈ cuts, if Cross L s then quadMass P L else 0 := by
      simpa using quad_width P (Equiv.refl _) s
    rw [eq,eq]
    fin_cases i <;> simp +decide [cuts,Cross]
  rename_i h
  have mem := j.property
  simp only [cuts,mem_insert,mem_singleton] at mem
  obtain ⟨w,a,b,c,d,e,f⟩ := quad_profile P (Equiv.refl _)
  simp only [Equiv.refl_apply] at w a b c d e f
  rcases mem with hj|hj|hj|hj|hj|hj|hj
  all_goals try exact (h (by rw [hj]; decide)).elim
  all_goals
    rw [hj,w]
    simp +decide [show ({0,1} : Finset (Fin 4))ᶜ = {2,3} by decide,
      show ({0,2} : Finset (Fin 4))ᶜ = {1,3} by decide,
      show ({0,3} : Finset (Fin 4))ᶜ = {1,2} by decide,cutDistance,
      show ({2,1} : Finset (Fin 4)) = {1,2} by decide,
      show ({3,1} : Finset (Fin 4)) = {1,3} by decide,
      show ({3,2} : Finset (Fin 4)) = {2,3} by decide,a,b,c,d,e,f]
    ring

theorem gram_mass_width (P : Cuts (Fin 4)) (full : GramFull P) (s : Finset (Fin 4)) :
    width P.w s = jointWidth cuts (gramMass (cutDistance P)) s := by
  let f (L) := if Cross L s then quadMass P L else 0
  calc
    _ = ∑ L ∈ cuts, f L := by simpa [f] using quad_width P (Equiv.refl _) s
    _ = _ := by
      rw [← sum_attach cuts f]
      simp only [jointWidth,gram_mass_eq P full]
      rfl

theorem gram_mass_sum (P : Cuts (Fin 4)) (full : GramFull P) :
    ∑ j : ↥cuts, gramMass (cutDistance P) j = gramWidth (cutDistance P) := by
  rw [← ((gram_full_width_iff P).mp full).2,gram_mass_width P full]
  refine sum_congr rfl fun j _ => ?_
  exact (if_pos ((classify _).mpr (.inl j.property))).symm

/-- At zero width the normalized weights are zero and the Gibbs law
is uniform. No simplex assumption on the zero vector is needed. -/
def gramWeights (D : Fin 4 → Fin 4 → ℝ) (j : ↥cuts) : ℝ :=
  gramMass D j / gramWidth D

variable {B I : Type} [Fintype B] [Fintype I] [Nonempty I]

theorem gram_gibbs_eq (P : Cuts (Fin 4)) (full : GramFull P)
    (T : B → Finset (Fin 4)) (t : B → ℕ) (S : I → Finset (Fin 4)) (x : I → ℕ) (k : ℕ) :
    P.quoteSupply S x k - (∑ a, (t a : ℝ) * width P.w (T a)) =
      ∑ j : ↥cuts, gramMass (cutDistance P) j *
        rowSurplus (cutPayoff cuts T t S x k)
          (gibbsBits (jointScore (cutPayoff cuts T t S x k) (gramWeights (cutDistance P)))) j := by
  let D := cutDistance P
  have total : width P.w univ = gramWidth D := ((gram_full_width_iff P).mp full).2
  have nn (j : ↥cuts) : 0 ≤ gramMass D j := by
    rw [show D = cutDistance P from rfl,gram_mass_eq P full]
    exact quadMass_nonneg P _
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with zero|pos
  · have off (j : ↥cuts) : gramMass (cutDistance P) j = 0 := by
      have le := single_le_sum (f := gramMass D) (fun i _ => nn i) (mem_univ j)
      exact le_antisymm (le.trans_eq ((gram_mass_sum P full).trans (zero.trans total).symm)) (nn _)
    simp [off,Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  have pos' := pos.trans_eq total
  have hq : gramWeights D ∈ stdSimplex ℝ (↥cuts) := by
    refine ⟨fun j => div_nonneg (nn j) pos'.le,?_⟩
    unfold gramWeights
    rw [← sum_div,gram_mass_sum P full,div_self pos'.ne']
  have scale (j : ↥cuts) : width P.w univ * gramWeights D j = gramMass D j := by
    rw [total,gramWeights,mul_div_cancel₀ _ pos'.ne']
  have w (s) : width P.w s = width P.w univ * jointWidth cuts (gramWeights D) s := by
    rw [gram_mass_width P full s,jointWidth,jointWidth,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : Cross j.val s <;> simp [h,scale,D]
  rw [joint_margin_eq cuts hq P pos w]
  let A := cutPayoff cuts T t S x k
  have avg : ∑ j, gramWeights D j * rowSurplus A (gibbsBits (jointScore A (gramWeights D))) j =
      jointMargin A (gramWeights D) :=
    (joint_average A hq _).trans (gibbs_bits_eq _)
  rw [← avg,mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_assoc,scale]

theorem gram_surplus_iff (P : Cuts (Fin 4)) (full : GramFull P)
    (T : B → Finset (Fin 4)) (t : B → ℕ) (S : I → Finset (Fin 4)) (x : I → ℕ) (k : ℕ) (b : ℝ) :
    width P.w univ * b ≤ P.quoteSupply S x k - ∑ a, (t a : ℝ) * width P.w (T a) ↔
      ∃ p ∈ stdSimplex ℝ I, gramWidth (cutDistance P) * b ≤
        ∑ j : ↥cuts, gramMass (cutDistance P) j * rowSurplus (cutPayoff cuts T t S x k) p j := by
  rw [((gram_full_width_iff P).mp full).2]
  constructor
  · rw [gram_gibbs_eq P full]
    exact fun h => ⟨_,gibbs_bits_mem _,h⟩
  rintro ⟨p,hp,h⟩
  simp only [gram_mass_eq P full] at h
  exact h.trans (four_weighted_surplus P hp)

#print axioms gram_mass_eq
#print axioms gram_mass_width
#print axioms gram_mass_sum
#print axioms gram_gibbs_eq
#print axioms gram_surplus_iff
end ATG.Geo
