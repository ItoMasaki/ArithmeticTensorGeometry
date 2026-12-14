import CompareStrict
import CompareCompact
import CompareSeparator

/-! Extension of an ordinary spectral point along a semiring homomorphism.
Compactness turns failure to extend into a finite uniform discrepancy.
Comparison of all powers rules out strict separation on the image. -/

namespace ATG.Strassen
open Finset

variable {A B : Type*} [CommSemiring A] [CommSemiring B]
  {r : A → A → Prop} {s : B → B → Prop}

/-- The domain and codomain may have different universe levels.
Even when the target spectrum is empty, one finite test family suffices. -/
theorem extension_gap (hb : Laws s) (e : A →+* B) (f : Point r)
    (failure : ¬ ∃ g : Point s, ∀ x, g.val (e x) = f.val x) :
    ∃ (F : Finset A) (δ : ℝ), 0 < δ ∧ ∀ g : Point s, ∃ x ∈ F, δ < |g.val (e x) - f.val x| := by
  classical
  let I := A × {δ : ℝ // 0 < δ}
  let U (i : I) := {p : B → ℝ | i.2.val < |p (e i.1) - f.val i.1|}
  have op (i : I) : IsOpen (U i) :=
    isOpen_lt continuous_const (((continuous_apply (e i.1)).sub continuous_const).abs)
  have cover : (Set.range fun g : Point s => (g.val : B → ℝ)) ⊆ ⋃ i, U i := by
    rintro _ ⟨g,rfl⟩
    obtain ⟨x,hx⟩ := not_forall.mp (show ¬ ∀ x, g.val (e x) = f.val x from
      fun h => failure ⟨g,h⟩)
    have pos := abs_pos.mpr (sub_ne_zero.mpr hx)
    exact Set.mem_iUnion.mpr ⟨(x,⟨_,half_pos pos⟩), half_lt_self pos⟩
  obtain ⟨T,hT⟩ := (compact hb).elim_finite_subcover U op cover
  let base : I := (0,⟨1,zero_lt_one⟩)
  obtain ⟨a,_,least⟩ := exists_min_image (insert base T) (fun i => i.2.val)
    ⟨base,mem_insert_self _ _⟩
  refine ⟨T.image Prod.fst,a.2.val,a.2.property,fun g => ?_⟩
  obtain ⟨i,hi,far⟩ := Set.mem_iUnion₂.mp (hT (show (g.val : B → ℝ) ∈
    Set.range (fun p : Point s => (p.val : B → ℝ)) from ⟨g,rfl⟩))
  exact ⟨i.1,mem_image_of_mem Prod.fst hi,(least i (mem_insert_of_mem hi)).trans_lt far⟩

variable [Nontrivial B] [NoZeroDivisors B]

/-- Add one to both sides to keep the comparison target nonzero.
The same copy constant controls every power and disappears in the limit. -/
theorem image_inequality (ha : Laws r) (hb : Laws s)
    (nz : ∀ m : ℕ, m ≠ 0 → (m:B) ≠ 0) (e : A →+* B) (f : Point r)
    (pres : ∀ x y, s (e x) (e y) → f.val x ≤ f.val y) {x y : A}
    (strict : ∀ g : Point s, g.val (e x) < g.val (e y)) : f.val x ≤ f.val y := by
  have pos : 0 < f.val (y+1) := by
    rw [map_add,map_one]
    exact add_pos_of_nonneg_of_pos (f.nonneg ha y) zero_lt_one
  have hy : e (y+1) ≠ 0 := by
    intro hz
    have bad := pres (y+1) 0 (by rw [hz,map_zero]; exact hb.refl _)
    rw [map_zero] at bad
    exact (not_le.mpr pos) bad
  have plus (g : Point s) : g.val (e (x+1)) < g.val (e (y+1)) := by
    simp only [map_add]
    exact add_lt_add_right (strict g) _
  obtain ⟨C,hC⟩ := strict_comparison hb nz hy plus
  by_contra! bad
  have gap : 1 < f.val (x+1) / f.val (y+1) := by
    apply (one_lt_div pos).mpr
    rw [map_add,map_add]
    exact add_lt_add_right bad _
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C:ℝ) gap
  rw [div_pow,lt_div_iff₀ (pow_pos pos _)] at hn
  have le := pres ((x+1)^n) ((C:A)*(y+1)^n) (by
    rw [map_pow,map_mul,map_natCast,map_pow]
    exact hC n)
  rw [map_pow,map_mul,map_natCast,map_pow] at le
  exact (not_le.mpr hn) le

/-- A spectral point extends whenever it respects every comparison
induced by the map. The map need not be injective. -/
theorem point_extension (ha : Laws r) (hb : Laws s)
    (nz : ∀ m : ℕ, m ≠ 0 → (m:B) ≠ 0) (e : A →+* B) (f : Point r)
    (pres : ∀ x y, s (e x) (e y) → f.val x ≤ f.val y) :
    ∃ g : Point s, ∀ x, g.val (e x) = f.val x := by
  by_contra bad
  obtain ⟨F,δ,hd,far⟩ := extension_gap hb e f bad
  obtain ⟨x,y,hxy,sep⟩ := polynomial_separate ha f F hd
  exact (not_le.mpr hxy) (image_inequality ha hb nz e f pres
    (fun g => sep (g.val.comp e) (far g)))

#print axioms extension_gap
#print axioms image_inequality
#print axioms point_extension
end ATG.Strassen
