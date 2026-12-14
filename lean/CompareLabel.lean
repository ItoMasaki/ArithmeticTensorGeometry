import CompareRawMaps

/-! A single shared label. Sites outside the support have a unique
coordinate. Agreement is witnessed by a common value of the label. -/
noncomputable section
namespace ATG.Ordinary
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι : Type}

/-- The diagonal tensor on the specified support with alphabet `Fin d`. -/
def label (K : Type) [RCLike K] (S : Finset ι) (d : ℕ) : Raw ι K where
  axis i := i ∈ S → Fin d
  finite _ := inferInstance
  entry x := if ∃ v : Fin d, ∀ i hi, x i hi = v then 1 else 0

theorem label_entry (K : Type) [RCLike K] (S : Finset ι) (d : ℕ)
    (x : Key (label K S d).axis) :
    (label K S d).entry x = if ∃ v : Fin d, ∀ i hi, x i hi = v then 1 else 0 := rfl

#print axioms label_entry
end ATG.Ordinary
