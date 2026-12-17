import GeoRateReduce
import PrecisionBudgetCriterion

/-! The asymptotic comparison for all finite menus at a fixed placement
is equivalent to a single comparison test on the distinct positive-width
supports of that placement. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset

variable {ι I A : Type} [Fintype I] [Fintype A] [DecidableEq A]

/-- One fixed selector charge for the largest multiplicity of a branch. -/
def duplicateBits (f : I → A) : ℕ :=
  Nat.clog 2 (univ.sup fun a => Fintype.card {p // f p = a})

theorem duplicateBits_zero (f : I → A) (h : Function.Injective f) :
    duplicateBits f = 0 := by
  apply Nat.clog_of_right_le_one
  apply Finset.sup_le
  intro a _
  apply Fintype.card_le_one_iff.mpr
  exact fun p q => Subtype.ext (h (p.property.trans q.property.symm))

theorem duplicate_tags (f : I → A) :
    ∃ tag : I → Fin (2^duplicateBits f), ∀ p q, f p = f q → tag p = tag q → p = q := by
  classical
  have emb (a : A) : Nonempty ({p // f p = a} ↪ Fin (2^duplicateBits f)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Nat.le_pow_iff_clog_le (by decide : 1 < 2)]
    exact Nat.clog_mono_right 2 (le_sup (f := fun a => Fintype.card {p // f p = a})
      (mem_univ a))
  let e (a : A) := Classical.choice (emb a)
  refine ⟨fun p => e (f p) ⟨p,rfl⟩,?_⟩
  have aux (a : A) (p q : I) (hp : f p = a) (hq : f q = a)
      (he : e a ⟨p,hp⟩ = e a ⟨q,hq⟩) : p = q :=
    congrArg Subtype.val ((e a).injective he)
  intro p q h he
  have eq (a : A) (h : f q = a) : e (f q) ⟨q,rfl⟩ = e a ⟨q,h⟩ := by subst a; rfl
  exact aux (f p) p q rfl h.symm (he.trans (eq _ h.symm))

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty I] [Nonempty A]
    [DecidableEq I] {S : A → Finset ι} {w : A → ℝ} {δ C : ℝ}

omit [Nonempty A] [DecidableEq I] in
/-- A relation on repeated branches gives one on a normalized supply in
the larger menu, at exactly the original peak budget. -/
theorem pack_comparison {J : Type} [Fintype J] [DecidableEq J] (S : A → Finset ι)
    (hw : ∀ a, 0 < w a) (g : J → A) (f : I → A)
    {t : J → ℕ} {x : I → ℕ} {k : ℕ} (rel : target (S ∘ g) t ≤ supply (S ∘ f) x k) :
    target S (packedDemand g t) ≤
      supply S (budgetCaps w (peakCost (w ∘ f) x)) (k + duplicateBits f) := by
  obtain ⟨tag,sep⟩ := duplicate_tags f
  have h := rel.trans (normalized_supply (S ∘ f) (fun i => hw (f i)) x k)
  exact ((target_packed S g t).trans h).trans
    (supply_packed S f tag sep (budgetCaps w (peakCost (w ∘ f) x)) k)

omit [Nonempty A] in
theorem BudgetTest.pullback (test : BudgetTest S w δ C)
    (hw : ∀ a, 0 < w a) (f : I → A) :
    BudgetTest (S ∘ f) (w ∘ f) δ (C + (duplicateBits f : ℝ)*δ) := by
  apply (peakTest_iff_budgetTest _ (fun i => hw (f i))).mp
  intro t x k rel
  have h := test _ (peak_nonneg (fun i => hw (f i)) x) _ _ (pack_comparison S hw f f rel)
  rw [packedDemand_cost,Nat.cast_add] at h
  apply h.trans
  exact le_of_eq (by ring)

/-- One constant works for arbitrary independent demand and supply
families drawn from the same menu. The extra selector charge depends
only on supply multiplicity. No charge is made for demand multiplicity. -/
theorem rate_iff_uniform (S : A → Finset ι) (hw : ∀ a, 0 < w a) :
    PeakRateTest S w δ ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
        ∀ (J B : Type) [Fintype J] [DecidableEq J] [Fintype B] [Nonempty B]
          (g : J → A) (f : B → A) t x k,
          target (S ∘ g) t ≤ supply (S ∘ f) x k →
          demandCost (w ∘ g) t ≤
            (1+ε) * (peakCost (w ∘ f) x + ((k:ℝ) + duplicateBits f)*δ) + C := by
  constructor
  · intro test ε he
    obtain ⟨C,bound⟩ := test ε he
    refine ⟨C,?_⟩
    intro J B _ _ _ _ g f t x k rel
    have h := bound _ _ _ (pack_comparison S hw g f rel)
    rw [packedDemand_cost,Nat.cast_add] at h
    have hb := budgetCaps_peak_le hw (peak_nonneg (w := w ∘ f) (fun i => hw (f i)) x)
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add hb le_rfl) (by positivity : 0 ≤ 1+ε)) le_rfl)
  intro uniform ε he
  obtain ⟨C,bound⟩ := uniform ε he
  refine ⟨C,?_⟩
  simpa only [Function.comp_id,duplicateBits_zero id Function.injective_id,Nat.cast_zero,
    add_zero] using bound A A id id

theorem PeakRateTest.pullback (test : PeakRateTest S w δ)
    (hw : ∀ a, 0 < w a) (f : I → A) : PeakRateTest (S ∘ f) (w ∘ f) δ := by
  intro ε he
  obtain ⟨C,bound⟩ := (rate_iff_uniform S hw).mp test ε he
  refine ⟨C + (1+ε)*((duplicateBits f : ℝ)*δ),fun t x k rel => ?_⟩
  apply (bound I I f f t x k rel).trans
  exact le_of_eq (by ring)

/-- Reordering, repeating and deleting copies down to one per support
leave the rate test unchanged. -/
theorem rate_iff_surjective (S : A → Finset ι) (hw : ∀ a, 0 < w a) (f : I → A)
    (surj : Function.Surjective f) :
    PeakRateTest (S ∘ f) (w ∘ f) δ ↔ PeakRateTest S w δ := by
  refine ⟨fun test => ?_,fun test => test.pullback hw f⟩
  obtain ⟨g,hg⟩ := surj.hasRightInverse
  simpa only [Function.comp_assoc,hg.comp_eq_id,Function.comp_id] using
    test.pullback (fun i => hw (f i)) g

/-- A fixed placement has just one canonical family of supports. -/
abbrev PositiveSupport (W : Finset ι → ℝ) := {L : Finset ι // 0 < W L}

def canonicalSupport (W : Finset ι → ℝ) (a : PositiveSupport W) : Finset ι := a.val

theorem canonical_rate_iff (W : Finset ι → ℝ) [Nonempty (PositiveSupport W)] (δ : ℝ) :
    PeakRateTest (canonicalSupport W) (W ∘ canonicalSupport W) δ ↔
      ∀ (J : Type) [Fintype J] [Nonempty J] [DecidableEq J] (T : J → Finset ι),
        (∀ j, 0 < W (T j)) → PeakRateTest T (W ∘ T) δ := by
  constructor
  · intro test J _ _ _ T hw
    exact test.pullback (fun a => a.property) (fun j => ⟨T j,hw j⟩)
  · exact fun test => test (PositiveSupport W) (canonicalSupport W) (fun a => a.property)

/-- All positive menus can therefore be handled by a single normalized
test with finitely many demands at each fixed tolerance and budget. -/
theorem canonical_frontier_iff (W : Finset ι → ℝ) [Nonempty (PositiveSupport W)]
    (hp : 0 < δ) :
    FrontierRateTest (canonicalSupport W) (W ∘ canonicalSupport W) δ ↔
      ∀ (J : Type) [Fintype J] [Nonempty J] [DecidableEq J] (T : J → Finset ι),
        (∀ j, 0 < W (T j)) → FrontierRateTest T (W ∘ T) δ := by
  rw [← peakRateTest_iff_frontier (fun a => a.property) hp,canonical_rate_iff]
  constructor
  · intro test J _ _ _ T hw
    exact (peakRateTest_iff_frontier hw hp).mp (test J T hw)
  · intro test J _ _ _ T hw
    exact (peakRateTest_iff_frontier hw hp).mpr (test J T hw)

#print axioms duplicateBits_zero
#print axioms duplicate_tags
#print axioms pack_comparison
#print axioms BudgetTest.pullback
#print axioms rate_iff_uniform
#print axioms PeakRateTest.pullback
#print axioms rate_iff_surjective
#print axioms canonical_rate_iff
#print axioms canonical_frontier_iff
end ATG.Precision
