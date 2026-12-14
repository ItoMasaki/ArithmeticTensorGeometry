import CompareTensor
import CompareTranslate
import CompareSupply
import LiftIntegral
import LiftDigits

/-! Concrete instances of the two comparison premises of v0.6.6.
All tensor formats, finite index sets and block lengths are quantified.
Only the legacy Spectrum adapter needs a nontrivial label at every point. -/
noncomputable section
namespace ATG.Ordinary
open ATG.ModOrder ATG.Precision ATG.Lift Finset

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [RCLike K]

def evaluate (f : Points ι K) : Evaluation ι K :=
  fun _ _ Z => f.val (cls (Raw.ofData Z))

/-- Comparison for arbitrary target and supply formats. Even when the
supply is zero the point space is nonempty, so strict tests cannot pass. -/
theorem fixedComparison (K : Type) [RCLike K] (A : ι → Type) [∀ i, Fintype (A i)]
    {B : ι → Type} [∀ i, Fintype (B i)] (Y : Tensor B) :
    FixedComparison (evaluate (K := K)) A Y := by
  intro n Z _ne tests
  let X := Raw.ofData Z
  let W := Raw.ofData (fun u => (power Y n u : K))
  have strict (f : Points ι K) : f.val (cls X) < f.val (cls W) := by
    unfold W
    rw [cast_pow, cls_pow, map_pow]
    exact tests f
  obtain ⟨C,_,h⟩ := spectral_comparison strict
  exact to_copies (C := C) (fun m _ => h m)

variable [Fintype I] [DecidableEq I] {S : I → Finset ι}

/-- Any evaluation family containing the complete ordinary spectrum
satisfies the v0.6.6 comparison premise. -/
theorem comparison_of_complete {O : Spectrum S K}
    (all : ∀ f : Points ι K, ∃ g : O.Point, ∀ (A : ι → Type) [∀ i, Fintype (A i)]
      (Z : Data K A), O.eval g A Z = evaluate f A Z) : SpectralComparison O := by
  intro t x n Z ne strict
  refine fixedComparison K _ (supply S x 0).entries n Z ne (fun f => ?_)
  obtain ⟨g,eq⟩ := all f
  rw [← eq, ← eq]
  exact strict g

def Active (K : Type) [RCLike K] (S : I → Finset ι) : Prop :=
  ∀ f : Points ι K, ∃ i, 1 < f.val (cls (label K (S i) 2))

omit [Fintype I] [DecidableEq I] in
/-- A full-set label suffices for the activity field of Spectrum. -/
theorem active_of_full (K : Type) [RCLike K] (full : ∃ i, S i = univ) : Active K S := by
  obtain ⟨i,hi⟩ := full
  intro f
  refine ⟨i,?_⟩
  rw [hi, cls_label_full]
  have eq := map_natCast f.val 2
  norm_num at eq
  rw [eq]; norm_num

/-- Values, local selection, and evaluation of the actual direct sum
are consequences of ordinary spectral point laws and tensor identities. -/
def spectrum (K : Type) [RCLike K] (S : I → Finset ι) (active : Active K S) :
    Spectrum S K where
  Point := Points ι K
  eval := evaluate
  select f A B _ _ e Y := by
    apply f.mono
    apply cls_le.mpr
    exact Raw.Res.of_select e (fun _ => rfl)
  value f i := f.val (cls (label K (S i) 2))
  on_bit f i := by unfold evaluate; rw [cls_label_bit]
  one_le f i := by
    apply f.lower laws
    intro z
    have eq := (cls_eq_zero _).mp z
    let x : Key (label K (S i) 2).axis := fun _ _ => 0
    have val := congrFun eq x
    rw [label_entry, if_pos (show ∃ v : Fin 2, ∀ j hj, x j hj = v from ⟨0,fun _ _ => rfl⟩)] at val
    exact one_ne_zero val
  nontrivial := active
  on_sum f x := by
    unfold evaluate
    rw [cls_supply,map_sum]
    simp only [map_pow]

theorem spectralComparison (K : Type) [RCLike K] (active : Active K S) :
    SpectralComparison (spectrum K S active) :=
  comparison_of_complete (fun f => ⟨f,fun _ _ _ => rfl⟩)

variable [Nonempty I]

theorem diagonal_ordinary (K : Type) [RCLike K] (active : Active K S) (D : ℕ) :
    DiagonalLift (spectrum K S active) false D :=
  ordinary_lift (spectralComparison K active) D

theorem diagonal_full (K : Type) [RCLike K] (full : ∃ i, S i = univ) (D : ℕ) :
    DiagonalLift (spectrum K S (active_of_full K full)) false D :=
  diagonal_ordinary K (active_of_full K full) D

/-- The general mixed-error case now has only the digit construction
left as a lifting premise. -/
theorem diagonal_grid_of_digits {D : ℕ} (active : Active K S) (gen : DigitConstruction K S D) :
    DiagonalLift (spectrum K S active) true D :=
  grid_lift_of_digits (spectralComparison K active) gen

#print axioms fixedComparison
#print axioms comparison_of_complete
#print axioms spectralComparison
#print axioms diagonal_ordinary
#print axioms diagonal_full
#print axioms diagonal_grid_of_digits
end ATG.Ordinary
