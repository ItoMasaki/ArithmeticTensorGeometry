import ModularSegment
import GeoCut

/-! Modular spectral spaces in finite-list coordinates. Store 2^H so
that the zero tensor has value zero even on collapsed placements.
A change of presentation can combine several axes at the same location,
provided it commutes with selecting keys by location. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision ATG.ModOrder Finset
open scoped Classical

variable {E ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def side (p : ι → E) (U : Set E) := univ.filter fun i => p i ∈ U

/-- A coordinate change respects the spatial blocks of the keys. -/
def Regroups (p : ι → E) (q : κ → E) (X : Based ι) (Y : Based κ) : Prop :=
  ∃ e : Key X.axis ≃ Key Y.axis, (∀ x, X.entries x = Y.entries (e x)) ∧
    ∀ (U : Set E) x y, e (mix (side p U) x y) = mix (side q U) (e x) (e y)

omit [DecidableEq ι] in
private def extendKey (X : Based ι) : Key X.axis ≃ Key (addSite X).axis where
  toFun x
    | none => ()
    | some i => x i
  invFun y i := y (some i)
  left_inv _ := rfl
  right_inv y := by
    funext i
    cases i with
    | none => exact Subsingleton.elim (α := Unit) _ _
    | some _ => rfl

theorem regroups_addSite (p : ι → E) (z : E) (X : Based ι) :
    Regroups p (fun a => Option.elim a z p) X (addSite X) := by
  refine ⟨extendKey X,fun _ => rfl,fun U x y => ?_⟩
  funext i
  cases i with
  | none => exact Subsingleton.elim (α := Unit) _ _
  | some i => simp [extendKey,mix,side]

/-- At positive diameter, all tensors on a placement must use the same
modular spectral point and scale. No comparison-reflection or geodesic
extension assumption is included in the definition. -/
structure ModularSpace (E : Type) [MetricSpace E] where
  value : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (ι → E) → Based ι → ℝ
  zero : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → E) (X : Based ι),
    value p X = 0 ↔ X.entries = 0
  mono : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → E), Monotone (value p)
  constant : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → E), (∀ i j, p i = p j) →
    ∀ X : Based ι, X.entries ≠ 0 → value p X = 1
  chart : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → E), (∃ i j, p i ≠ p j) →
    ∃ (P : ModularPoint ι) (a : ℝ), 0 < a ∧ ∀ X, value p X = P.Φ X ^ a
  wire : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → E) (i j : ι),
    value p (diag {i,j} 1) = (2:ℝ) ^ dist (p i) (p j)
  compatible : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : ι → E) (q : κ → E) (X : Based ι) (Y : Based κ),
    Regroups p q X Y → value p X = value q Y

namespace ModularSpace
variable [MetricSpace E] (S : ModularSpace E)

theorem addSite_value (p : ι → E) (z : E) (X : Based ι) :
    S.value (fun a => Option.elim a z p) (addSite X) = S.value p X :=
  (S.compatible _ _ _ _ (regroups_addSite p z X)).symm

def widthAt (p : ι → E) (s : Finset ι) : ℝ :=
  Real.log (S.value p (diag s 1)) / Real.log 2

theorem width_pair (p : ι → E) (i j : ι) :
    S.widthAt p {i,j} = dist (p i) (p j) := by
  rw [widthAt,S.wire,Real.log_rpow (by norm_num : (0:ℝ)<2),
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

/-- Recover the scale from the full support, then recover every binary
diagonal of this placement using that same point. -/
theorem normalized (p : ι → E) (hp : ∃ i j, p i ≠ p j) :
    0 < S.widthAt p univ ∧ ∃ P : ModularPoint ι, ∀ s : Finset ι,
      P.Φ (diag s 1) = (2:ℝ) ^ (S.widthAt p s / S.widthAt p univ) := by
  obtain ⟨P,a,ha,eval⟩ := S.chart p hp
  obtain ⟨i,_⟩ := hp
  letI : Nonempty ι := ⟨i⟩
  have price (s) : S.widthAt p s = a * P.price s := by
    rw [widthAt,eval,Real.log_rpow (zero_lt_one.trans_le (P.one_le_diag _)),
      ModularPoint.price,mul_div_assoc]
  have full : S.widthAt p univ = a := by rw [price,P.price_univ,mul_one]
  rw [full]
  refine ⟨ha,P,fun s => ?_⟩
  rw [price,mul_comm,mul_div_cancel_right₀ _ ha.ne',P.diag_eq]

#print axioms addSite_value
#print axioms width_pair
#print axioms normalized
end ModularSpace
end ATG.Geo
