import CompareTensor
import CompareExtension
import CompareDescent
import ComparePolyRate

/-! Invariance under arbitrary scalar extension. The restriction over L
is fixed before taking powers. Descending its powers uses polynomially
many copies over K, even when L has infinite degree over K. -/
noncomputable section
namespace ATG.Ordinary
open ATG.Strassen

variable {ι K L : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Field K] [Field L]

theorem image_mono (e : K →+* L) (f : Points ι K) {a b : Classes ι K}
    (ab : baseChange ι e a ≤ baseChange ι e b) : f.val a ≤ f.val b := by
  obtain ⟨X,rfl⟩ := cls_surj a
  obtain ⟨Y,rfl⟩ := cls_surj b
  rw [baseChange_cls,baseChange_cls,cls_le] at ab
  obtain ⟨d,hd⟩ := descent_cls ab
  refine poly_le (f.nonneg laws _) (f.nonneg laws _) d (fun n => ?_)
  have bound := f.mono (hd n)
  simpa only [map_pow, map_mul, map_add, map_one, map_natCast, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one] using bound

/-- A single extension works for every tensor simultaneously. -/
theorem extend_point (e : K →+* L) (f : Points ι K) :
    ∃ g : Points ι L, ∀ a, g.val (baseChange ι e a) = f.val a :=
  point_extension laws laws cast_ne_zero (baseChange ι e) f
    (fun _ _ => image_mono e f)

def restrict_point (e : K →+* L) (g : Points ι L) : Points ι K where
  val := g.val.comp (baseChange ι e)
  mono h := g.mono (baseChange_mono e h)

/-- Equality of joint evaluation sets on any family over the ground
field. Both the family and the extension may be infinite. -/
theorem joint_evaluations (e : K →+* L) {J : Type*} (X : J → Raw ι K) :
    Set.range (fun f : Points ι K => fun j => f.val (cls (X j))) =
    Set.range (fun g : Points ι L => fun j => g.val (cls (Raw.map e (X j)))) := by
  ext v
  constructor
  · rintro ⟨f,rfl⟩
    obtain ⟨g,hg⟩ := extend_point e f
    exact ⟨g, funext fun j => hg (cls (X j))⟩
  · rintro ⟨g,rfl⟩
    exact ⟨restrict_point e g,rfl⟩

#print axioms image_mono
#print axioms extend_point
#print axioms joint_evaluations
end ATG.Ordinary
