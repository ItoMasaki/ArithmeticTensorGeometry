import ModularSeparation
import ModularInsert
import ModularMetric

/-! Inserting a labeled site on a segment. Only two new binary wires
and trivial extensions of old nonzero tensors have prescribed values.
The finite obstruction includes each new wire once. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open ATG.ModOrder Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diag_iff (P : ModularPoint ι) (s : Finset ι) (r : ℝ) :
    P.Φ (diag s 1) = (2:ℝ)^r ↔ P.price s = r := by
  have strict : StrictMono (fun t : ℝ => (2:ℝ)^t) :=
    fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  rw [P.diag_eq]
  exact strict.injective.eq_iff

/-- The new label is permitted to coincide with an old one in the metric quotient. -/
def Inserts (P : ModularPoint ι) (a b : ι) (ρ : ℝ) (Q : ModularPoint (Option ι)) : Prop :=
  (∀ X : Based ι, Q.Φ (addSite X) = P.Φ X) ∧
  Q.wire (some a) none = ρ * P.wire a b ∧ Q.wire none (some b) = (1-ρ) * P.wire a b

variable {P : ModularPoint ι} {a b : ι} {ρ : ℝ} {Q : ModularPoint (Option ι)}

theorem Inserts.old_price (h : P.Inserts a b ρ Q) (s : Finset ι) :
    Q.price (s.map Function.Embedding.some) = P.price s := by
  rw [price,← Q.addSite_diag,h.1,price]

theorem Inserts.old_wire (h : P.Inserts a b ρ Q) (i j : ι) :
    Q.wire (some i) (some j) = P.wire i j := by
  simpa [wire] using h.old_price {i,j}

theorem Inserts.triple (h : P.Inserts a b ρ Q) :
    Q.price {some a,none,some b} = P.wire a b := by
  rw [← h.old_wire]
  apply Q.triple_of_between
  rw [h.2.1,h.2.2,h.old_wire]
  ring

abbrev Mark (ι : Type) := {X : Based ι // X.entries ≠ 0} ⊕ Bool

def wires (ι : Type) : Finset (Mark ι) := {.inr true,.inr false}

def probe (a b : ι) : Mark ι → Based (Option ι)
  | .inl X => addSite X.val
  | .inr true => diag {some a,none} 1
  | .inr false => diag {none,some b} 1

def request (P : ModularPoint ι) (a b : ι) (ρ : ℝ) : Mark ι → ℝ
  | .inl X => P.Φ X.val
  | .inr true => (2:ℝ)^(ρ * P.wire a b)
  | .inr false => (2:ℝ)^((1-ρ) * P.wire a b)

omit [Fintype ι] [DecidableEq ι] in
theorem diag_ne_zero (s : Finset ι) : (diag s 1).entries ≠ 0 := by
  let x : Key (diag s 1).axis := fun _ _ => 0
  apply Function.ne_iff.mpr
  refine ⟨x,?_⟩
  rw [diag_entry,if_pos (by intros; rfl)]
  exact one_ne_zero

omit [Fintype ι] in
theorem probe_ne_zero (a b : ι) (t : Mark ι) : (probe a b t).entries ≠ 0 := by
  match t with
  | .inl X => exact Function.ne_iff.mpr (addSite_nonzero (Function.ne_iff.mp X.property))
  | .inr true => exact diag_ne_zero _
  | .inr false => exact diag_ne_zero _

variable [Nonempty ι]

theorem request_pos (P : ModularPoint ι) (a b : ι) (ρ : ℝ) (t : Mark ι) :
    0 < P.request a b ρ t := by
  match t with
  | .inl X => exact (P.pos_iff _).mpr X.property
  | .inr true => exact Real.rpow_pos_of_pos (by norm_num) _
  | .inr false => exact Real.rpow_pos_of_pos (by norm_num) _

theorem inserts_iff : P.Inserts a b ρ Q ↔
    ∀ i, Q.Φ (probe a b i) = P.request a b ρ i := by
  constructor
  · rintro ⟨old,ha,hb⟩ (X|(_|_))
    · exact old X.val
    · exact (Q.diag_iff _ _).mpr hb
    · exact (Q.diag_iff _ _).mpr ha
  intro h
  refine ⟨fun X => ?_,(Q.diag_iff _ _).mp (h (.inr true)),(Q.diag_iff _ _).mp (h (.inr false))⟩
  by_cases hz : X.entries = 0
  · rw [(P.eq_zero_iff _).mpr hz]
    exact (Q.eq_zero_iff _).mpr (funext fun u => congrFun hz (fun i => u (some i)))
  exact h (.inl ⟨X,hz⟩)

theorem insertion_obstruction (P : ModularPoint ι) (a b : ι) (ρ : ℝ) :
    (¬ ∃ Q, P.Inserts a b ρ Q) ↔ Separated (probe a b) (P.request a b ρ) (wires ι) := by
  simp only [inserts_iff]
  exact (separation_iff _ (probe_ne_zero a b) _ (P.request_pos a b ρ) _
    ⟨.inr true,by simp [wires]⟩).symm

/-- The remaining comparison test uses only balanced targets with
equal numbers of the two marked wires. -/
def BalancedTest (P : ModularPoint ι) (a b : ι) (ρ : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n ↪ Mark ι) (C : Comparison n), (↑(wires ι) : Set _) ⊆ Set.range v →
    C.left (probe a b ∘ v) ≤ C.right (probe a b ∘ v) →
    C.lhs (P.request a b ρ ∘ v) ≤ C.rhs (P.request a b ρ ∘ v)

theorem insertion_iff (reflects : ReflectsStrict (Option ι))
    (P : ModularPoint ι) (a b : ι) (ρ : ℝ) :
    (∃ Q, P.Inserts a b ρ Q) ↔ P.BalancedTest a b ρ := by
  simp only [inserts_iff]
  exact realization_iff reflects _ (probe_ne_zero a b) _ (P.request_pos a b ρ) (wires ι)
    ⟨.inr true,by simp [wires]⟩

#print axioms Inserts.old_wire
#print axioms Inserts.triple
#print axioms insertion_obstruction
#print axioms insertion_iff
end ATG.Precision.ModularPoint
