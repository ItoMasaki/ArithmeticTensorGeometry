import ModularDiagonal
import ModularGlue
import Mathlib.Topology.MetricSpace.Completion

/-! Geometry on one finite placement. The logarithm here is used only on
binary diagonals, whose spectral values are at least one. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : ModularPoint ι)

def price (s : Finset ι) : ℝ := log (P.Φ (diag s 1)) / log 2

def wire (i j : ι) : ℝ := P.price {i,j}

theorem diag_eq (s : Finset ι) : P.Φ (diag s 1) = (2:ℝ) ^ P.price s := by
  rw [price,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    exp_log (lt_of_lt_of_le zero_lt_one (P.one_le_diag s))]

theorem price_nonneg (s : Finset ι) : 0 ≤ P.price s :=
  div_nonneg (log_nonneg (P.one_le_diag s)) (log_pos (by norm_num : (1:ℝ) < 2)).le

theorem price_mono : Monotone P.price := by
  intro s t h
  exact div_le_div_of_nonneg_right
    (log_le_log (zero_lt_one.trans_le (P.one_le_diag s)) (P.diag_mono h))
    (log_pos (by norm_num : (1:ℝ) < 2)).le

@[simp] theorem price_univ [Nonempty ι] : P.price univ = 1 := by
  rw [price,P.diag_univ,div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem price_le_one [Nonempty ι] (s : Finset ι) : P.price s ≤ 1 :=
  (P.price_mono (subset_univ s)).trans_eq P.price_univ

theorem price_small {s : Finset ι} (hs : s.card ≤ 1) : P.price s = 0 := by
  rw [price,P.diag_small hs,log_one,zero_div]

theorem price_union {s t : Finset ι} (h : (s ∩ t).Nonempty) :
    P.price (s ∪ t) ≤ P.price s + P.price t := by
  have pos (u) := zero_lt_one.trans_le (P.one_le_diag u)
  unfold price
  rw [← add_div,← log_mul (pos s).ne' (pos t).ne']
  exact div_le_div_of_nonneg_right (log_le_log (pos _) (P.diag_union_le h))
    (log_pos (by norm_num : (1:ℝ) < 2)).le

@[simp] theorem wire_self (i : ι) : P.wire i i = 0 := P.price_small (by simp)
theorem wire_comm (i j : ι) : P.wire i j = P.wire j i := by rw [wire,wire,pair_comm]

theorem wire_le {i j : ι} {s : Finset ι} (hi : i ∈ s) (hj : j ∈ s) :
    P.wire i j ≤ P.price s :=
  P.price_mono (insert_subset hi (singleton_subset_iff.mpr hj))

theorem wire_triangle (i j k : ι) : P.wire i k ≤ P.wire i j + P.wire j k :=
  (P.wire_le (s := {i,j} ∪ {j,k}) (by simp) (by simp)).trans
    (P.price_union ⟨j,by simp⟩)

/-- Adding a point costs at most one wire to any point already present. -/
theorem insert_le {s : Finset ι} {i : ι} (hi : i ∈ s) (j : ι) :
    P.price (insert j s) ≤ P.price s + P.wire i j := by
  have eq : insert j s = s ∪ {i,j} := by
    ext x
    simp only [mem_union,mem_insert,mem_singleton]
    by_cases h : x = i
    · simp [h,hi]
    · simp [h,or_comm]
  rw [eq]
  exact P.price_union ⟨i,by simp [hi]⟩

/-- If a wire triangle is tight, the whole triple has the endpoint price. -/
theorem triple_of_between {a b p : ι} (eq : P.wire a p + P.wire p b = P.wire a b) :
    P.price {a,p,b} = P.wire a b := by
  refine le_antisymm ?_ (P.wire_le (by simp) (by simp))
  refine (P.insert_le (s := {p,b}) (i := p) (by simp) a).trans_eq ?_
  rw [P.wire_comm p a,add_comm]
  exact eq

/-- Changing each shared site is controlled by the sum of the wire lengths. -/
theorem price_transport {J : Type} (s : Finset J) (x y : J → ι) :
    |P.price (s.image x) - P.price (s.image y)| ≤ ∑ j ∈ s, P.wire (x j) (y j) := by
  classical
  have aux (f g : J → ι) :
      P.price (s.image f) ≤ P.price (s.image g) + ∑ j ∈ s, P.wire (f j) (g j) := by
    have add (t : Finset J) (ht : t ⊆ s) :
        P.price (t.image f ∪ s.image g) ≤
          P.price (s.image g) + ∑ j ∈ t, P.wire (f j) (g j) := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j t hj ih =>
        rw [image_insert,insert_union,sum_insert hj,← add_assoc,add_right_comm]
        have hg : g j ∈ t.image f ∪ s.image g :=
          mem_union_right _ (mem_image_of_mem _ (ht (mem_insert_self _ _)))
        rw [P.wire_comm (f j)]
        exact (P.insert_le hg (f j)).trans (add_le_add (ih ((subset_insert _ _).trans ht)) le_rfl)
    exact (P.price_mono subset_union_left).trans (add s (Subset.refl s))
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (aux x y),sub_le_iff_le_add'.mpr ?_⟩
  simpa only [P.wire_comm] using aux y x

/-- Give the labels a separate type so distinct points can induce
different geometries on the same label set. -/
structure Site (_P : ModularPoint ι) where
  label : ι

instance : PseudoMetricSpace P.Site where
  dist i j := P.wire i.label j.label
  dist_self i := P.wire_self i.label
  dist_comm i j := P.wire_comm i.label j.label
  dist_triangle i j k := P.wire_triangle i.label j.label k.label

abbrev Space := SeparationQuotient P.Site

def place (i : ι) : P.Space := SeparationQuotient.mk (⟨i⟩ : P.Site)

theorem place_surjective : Function.Surjective P.place := by
  intro x
  obtain ⟨⟨i⟩,rfl⟩ := SeparationQuotient.surjective_mk x
  exact ⟨i,rfl⟩

instance : Finite P.Space := Finite.of_surjective P.place P.place_surjective

@[simp] theorem place_dist (i j : ι) : dist (P.place i) (P.place j) = P.wire i j :=
  SeparationQuotient.dist_mk _ _

theorem place_eq (i j : ι) : P.place i = P.place j ↔ P.wire i j = 0 := by
  rw [← dist_eq_zero,place_dist]

/-- Diagonal prices factor through the metric quotient, even if
the two presentations have different cardinalities. -/
theorem price_eq_of_image_eq {s t : Finset ι} (h : P.place '' (s : Set ι) = P.place '' (t : Set ι)) :
    P.price s = P.price t := by
  have aux (u v : Finset ι) (hsub : P.place '' (u : Set ι) ⊆ P.place '' (v : Set ι)) :
      P.price u ≤ P.price v := by
    have bound (w : Finset ι) (hw : w ⊆ u) : P.price (w ∪ v) ≤ P.price v := by
      induction w using Finset.induction_on with
      | empty => simp
      | @insert i w hi ih =>
        obtain ⟨j,hj,eq⟩ := hsub ⟨i,hw (mem_insert_self _ _),rfl⟩
        rw [insert_union]
        apply (P.insert_le (mem_union_right w (show j ∈ v from hj)) i).trans
        rw [(P.place_eq _ _).mp eq,add_zero]
        exact ih ((subset_insert _ _).trans hw)
    exact (P.price_mono subset_union_left).trans (bound u (Subset.refl u))
  exact le_antisymm (aux _ _ h.le) (aux _ _ h.ge)

#print axioms price_union
#print axioms wire_triangle
#print axioms triple_of_between
#print axioms price_transport
#print axioms place_dist
#print axioms price_eq_of_image_eq
end ATG.Precision.ModularPoint
