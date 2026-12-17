import PrecisionRatePoint
import ModZero

/-! Rank bounds for modular spectral points. A nonzero entry gives an
exact rational restriction to the unit. Conversely one copy of the unit
for each basis key supplies any dyadic tensor on a nonempty site set. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open ATG.ModOrder Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (P : ModularPoint ι)

theorem nonneg (X : Based ι) : 0 ≤ P.Φ X := by
  let Z := pointSum (fun _ : Empty => X)
  have hz : Z.entries = 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    funext z
    exact (z i).1.elim
  have le : Z ≤ X := by
    change Rel Z.entries X.entries
    rw [hz]
    exact Rel.zero_left Z.axis X.dyadic
  simpa only [Z,P.sum,Fintype.sum_empty] using P.mono le

theorem one_le {X : Based ι} (h : ∃ x, X.entries x ≠ 0) : 1 ≤ P.Φ X := by
  classical
  obtain ⟨x,hx⟩ := h
  obtain ⟨a⟩ := ‹Nonempty ι›
  let U := pointProd (fun _ : Empty => X)
  let f : Maps U.axis X.axis Unit := fun i _ _ y =>
    if y = x i then (if i = a then (X.entries x)⁻¹ else 1) else 0
  have le : U ≤ X := by
    apply Rel.of_rational (f := f) U.dyadic X.dyadic
    funext z
    unfold run
    rw [Fintype.sum_unique,sum_eq_single x]
    · simp [f,prod_ite_eq',hx,U,pointProd]
    · intro y _ ne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      rw [prod_eq_zero (mem_univ i) (show f i default (z i) (y i) = 0 from if_neg hi),
        zero_mul]
    · simp
  simpa only [U,P.product,Fintype.prod_empty] using P.mono le

theorem le_card (X : Based ι) : P.Φ X ≤ (Fintype.card (Key X.axis) : ℝ) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty ι›
  let U := pointProd (fun _ : Empty => X)
  let D := pointSum (fun _ : Key X.axis => U)
  let d (x : Key X.axis) : Key D.axis := fun _ => ⟨x,fun e => e.elim⟩
  let f : Maps X.axis D.axis Unit := fun i _ x y =>
    if y.1 i = x then (if i = a then X.entries y.1 else 1) else 0
  have le : X ≤ D := by
    apply Rel.of_rational (f := f) X.dyadic D.dyadic
    funext x
    unfold run
    rw [Fintype.sum_unique,sum_eq_single (d x)]
    · have eq : D.entries (d x) = 1 := by
        unfold D pointSum
        dsimp only
        split
        · simp [U,pointProd]
        · rename_i no
          exact (no ⟨⟨x,fun _ e => e.elim⟩,fun _ => rfl⟩).elim
      rw [eq,mul_one]
      simp [f,d,prod_ite_eq']
    · intro y _ ne
      unfold D pointSum
      dsimp only
      split
      · rename_i h
        have bad : ∃ i, (y i).1 i ≠ x i := by
          by_contra! hall
          have same : h.choose.1 = x := by
            funext i
            exact (congrFun (congrArg Sigma.fst (h.choose_spec i)) i).symm.trans (hall i)
          apply ne
          funext i
          rw [h.choose_spec i]
          unfold d
          apply Sigma.ext same
          apply heq_of_eq
          funext e
          exact e.elim
        obtain ⟨i,hi⟩ := bad
        rw [prod_eq_zero (mem_univ i) (show f i default (x i) (y i) = 0 from if_neg hi),
          zero_mul]
      · rw [mul_zero]
    · simp
  simpa [D,P.sum,U,P.product] using P.mono le

theorem eq_zero_iff (X : Based ι) : P.Φ X = 0 ↔ X.entries = 0 := by
  constructor
  · intro hz
    funext x
    by_contra hx
    exact not_le_of_gt zero_lt_one ((P.one_le (X := X) ⟨x,hx⟩).trans_eq hz)
  intro hz
  let Z := pointSum (fun _ : Empty => X)
  have le : X ≤ Z := by
    change Rel X.entries Z.entries
    rw [hz]
    exact Rel.zero_left X.axis Z.dyadic
  exact le_antisymm (by simpa only [Z,P.sum,Fintype.sum_empty] using P.mono le) (P.nonneg X)

theorem pos_iff (X : Based ι) : 0 < P.Φ X ↔ X.entries ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (P.nonneg X), ne_comm, ne_eq, P.eq_zero_iff]

#print axioms eq_zero_iff
#print axioms pos_iff
#print axioms nonneg
#print axioms one_le
#print axioms le_card
end ATG.Precision.ModularPoint
