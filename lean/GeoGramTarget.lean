import GeoGramMinimum
import GeoGramFinite
import GeoGramSurplus

/-! A normalized geometric target test. The seven cut weights are fixed
by the distance table, including the Gaussian full width. One may
choose a branch distribution for each table, or a finite family for
each positive tolerance, uniformly over all tables. -/
noncomputable section
namespace ATG.Geo
open ATG.Partition ATG.Precision ATG.ModOrder Finset

def UnitGramData (D : Fin 4 → Fin 4 → ℝ) : Prop :=
  DistanceData D ∧ (distanceGram D).PosSemidef ∧ gramWidth D = 1

theorem unit_gram_data_iff (D : Fin 4 → Fin 4 → ℝ) :
    UnitGramData D ↔ ∃ P : Cuts (Fin 4),
      cutDistance P = D ∧ GramFull P ∧ width P.w univ = 1 := by
  constructor
  · rintro ⟨data,psd,one⟩
    obtain ⟨_,⟨P,rfl,_,full⟩,_⟩ := unique_geometric_width ((realizable_iff_gram data).mpr psd)
    exact ⟨P,rfl,full,((gram_full_width_iff P).mp full).2.trans one⟩
  rintro ⟨P,rfl,full,w⟩
  obtain ⟨det,eq⟩ := (gram_full_width_iff P).mp full
  exact ⟨cutDistance_data P,(cut_gram_iff P).mpr det,eq.symm.trans w⟩

theorem unit_gram_mass {D : Fin 4 → Fin 4 → ℝ} (h : UnitGramData D) :
    gramMass D ∈ stdSimplex ℝ (↥cuts) := by
  obtain ⟨P,rfl,full,_⟩ := (unit_gram_data_iff D).mp h
  exact ⟨fun j => by rw [gram_mass_eq P full]; exact quadMass_nonneg P _,
    (gram_mass_sum P full).trans h.2.2⟩

variable {B I : Type} [Fintype B] [Fintype I] [Nonempty I]

/-- A finite pool of branch distributions. Its size can depend on the
comparison and the requested margin. The same pool serves every table. -/
def GramCover (A : ↥cuts → I → ℝ) (b : ℝ) : Prop :=
  ∃ F : Finset (I → ℝ), (∀ p ∈ F, p ∈ stdSimplex ℝ I) ∧
    ∀ D, UnitGramData D → ∃ p ∈ F, b ≤ ∑ j, gramMass D j * rowSurplus A p j

theorem gram_cover_bound (A : ↥cuts → I → ℝ) (b : ℝ)
    (cover : GramCover A b) (D : Fin 4 → Fin 4 → ℝ) (h : UnitGramData D) :
    b ≤ jointMargin A (gramMass D) := by
  obtain ⟨_,ok,all⟩ := cover
  obtain ⟨p,hp,le⟩ := all D h
  exact le.trans (joint_average_le A (unit_gram_mass h) (ok p hp))

theorem gram_cover_approx (A : ↥cuts → I → ℝ) (b : ℝ)
    (bound : ∀ D, UnitGramData D → b ≤ jointMargin A (gramMass D))
    (ε : ℝ) (pos : 0 < ε) : GramCover A (b - ε) := by
  obtain ⟨F,ok,all⟩ := joint_finite_approx A ε pos
  refine ⟨F,ok,fun D h => ?_⟩
  obtain ⟨p,hp,le⟩ := all _ (unit_gram_mass h)
  exact ⟨p,hp,(sub_le_sub_right (bound D h) ε).trans le⟩

variable (T : B → Finset (Fin 4)) (t : B → ℕ) (S : I → Finset (Fin 4)) (x : I → ℕ)
    (k : ℕ) (ht : ∀ i, (T i).Nonempty) (hs : ∀ i, (S i).Nonempty)

theorem unit_gram_margin (P : Cuts (Fin 4)) (full : GramFull P) (one : width P.w univ = 1) :
    P.quoteSupply S x k - (∑ i, (t i : ℝ) * width P.w (T i)) =
      jointMargin (cutPayoff cuts T t S x k) (gramMass (cutDistance P)) := by
  have data := (unit_gram_data_iff _).mpr ⟨P,rfl,full,one⟩
  have weights : gramWeights (cutDistance P) = gramMass (cutDistance P) := by
    funext j
    rw [gramWeights,data.2.2,div_one]
  rw [gram_gibbs_eq P full,weights,joint_average _ (unit_gram_mass data),gibbs_bits_eq]
  rfl

include ht hs in
theorem gram_threshold_iff (b : ℝ) :
    (∀ P : Cuts (Fin 4), GramFull P → width P.w univ * b ≤
      P.quoteSupply S x k - ∑ i, (t i : ℝ) * width P.w (T i)) ↔
    ∀ D, UnitGramData D → b ≤ jointMargin (cutPayoff cuts T t S x k) (gramMass D) := by
  constructor
  · intro bound D h
    obtain ⟨P,rfl,full,one⟩ := (unit_gram_data_iff D).mp h
    have le := bound P full
    rwa [one,one_mul,unit_gram_margin T t S x k P full one] at le
  intro bound Q fullQ
  obtain ⟨P,full,one,least⟩ := gram_margin_min T t S x k ht hs
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (width_nonneg Q.w Q.nn _)) (least Q fullQ)
  rw [unit_gram_margin T t S x k P full one]
  exact bound _ ((unit_gram_data_iff _).mpr ⟨P,rfl,full,one⟩)

include ht hs in
theorem gram_finite_threshold_iff (b : ℝ) :
    (∀ P : Cuts (Fin 4), GramFull P → width P.w univ * b ≤
      P.quoteSupply S x k - ∑ i, (t i : ℝ) * width P.w (T i)) ↔
    ∀ ε : ℝ, 0 < ε → GramCover (cutPayoff cuts T t S x k) (b - ε) := by
  rw [gram_threshold_iff T t S x k ht hs]
  refine ⟨gram_cover_approx _ _,?_⟩
  intro cover D h
  by_contra! lt
  have pos := half_pos (sub_pos.mpr lt)
  linarith only [lt,gram_cover_bound _ _ (cover _ pos) D h]

include ht hs in
/-- Strict positivity on every normalized realization allows a single
finite pool at the requested threshold without any tolerance. -/
theorem gram_cover_of_strict (b : ℝ)
    (strict : ∀ P : Cuts (Fin 4), GramFull P → width P.w univ = 1 →
      b < P.quoteSupply S x k - ∑ i, (t i : ℝ) * width P.w (T i)) :
    GramCover (cutPayoff cuts T t S x k) b := by
  obtain ⟨P,full,one,least⟩ := gram_margin_min T t S x k ht hs
  have bound := (gram_threshold_iff T t S x k ht hs _).mp least
  have c := gram_cover_approx _ _ bound _ (sub_pos.mpr (strict P full one))
  rwa [sub_sub_cancel] at c

/-- The exact test at arbitrary scale, including collapsed placements.
The distribution may depend on all six distances. -/
theorem gram_weighted_target_iff [DecidableEq I] :
    (∀ P : Cuts (Fin 4), GramFull P → P.TargetTest S) ↔
    ∀ t x k, target S t ≤ supply S x k →
      ∀ D, DistanceData D → (distanceGram D).PosSemidef →
        ∃ p ∈ stdSimplex ℝ I, 0 ≤ ∑ j, gramMass D j * rowSurplus (cutPayoff cuts S t S x k) p j := by
  have eq (P : Cuts (Fin 4)) (full : GramFull P) (t x k) :=
    gram_surplus_iff P full S t S x k 0
  simp only [mul_zero,sub_nonneg] at eq
  constructor
  · intro all t x k rel D data psd
    obtain ⟨_,⟨P,rfl,_,full⟩,_⟩ := unique_geometric_width ((realizable_iff_gram data).mpr psd)
    exact (eq P full t x k).mp (all P full t x k rel)
  intro all P full t x k rel
  exact (eq P full t x k).mpr (all t x k rel _ (cutDistance_data P)
    ((cut_gram_iff P).mpr ((gram_full_width_iff P).mp full).1))

include hs in
/-- An exact criterion even if the optimal normalized margin is zero.
The finite distributions are chosen after the modular comparison and
before the geometric configuration. -/
theorem gram_finite_target_iff [DecidableEq I] :
    (∀ P : Cuts (Fin 4), GramFull P → P.TargetTest S) ↔
      ∀ t x k, target S t ≤ supply S x k → ∀ ε : ℝ, 0 < ε →
        GramCover (cutPayoff cuts S t S x k) (-ε) := by
  have eq (t x k) := gram_finite_threshold_iff S t S x k hs hs 0
  simp only [mul_zero,sub_nonneg,zero_sub] at eq
  exact ⟨fun all t x k rel => (eq t x k).mp (fun P full => all P full t x k rel),
    fun all P full t x k rel => (eq t x k).mpr (all t x k rel) P full⟩

#print axioms unit_gram_data_iff
#print axioms unit_gram_mass
#print axioms gram_cover_bound
#print axioms gram_cover_approx
#print axioms unit_gram_margin
#print axioms gram_threshold_iff
#print axioms gram_finite_threshold_iff
#print axioms gram_cover_of_strict
#print axioms gram_weighted_target_iff
#print axioms gram_finite_target_iff
end ATG.Geo
