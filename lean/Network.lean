import Propagation
import Discard

/-! Arbitrary finite sequences of fresh local draws, with spectator legs.
The expansion terms can share every draw. Only consecutive stages of a
single term extend the sample space by a fresh Cartesian factor. -/
noncomputable section
namespace ATG.Signed
open Finset ATG.Dyadic ATG.Modular

variable {Ω C E S : Type} [Fintype Ω] [Fintype C] [Fintype E] [Fintype S]

def Moment (v : Ω → C → ℝ) (r : ℝ) : Prop :=
  (∑ ω, ∑ c, (v ω c)^2) / (Fintype.card Ω : ℝ) ≤ r^2

theorem next_moment {v : Ω → C → ℝ} {r t : ℝ} (prev : Moment v r)
    (U : S → (C → ℝ) → E → ℝ)
    (local_bound : ∀ b, (∑ s, ∑ i, (U s b i)^2) / (Fintype.card S : ℝ)
       ≤ t^2 * ∑ c, (b c)^2) :
    Moment (fun w : Ω × S => U w.2 (v w.1)) (r*t) := by
  unfold Moment
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card Ω : ℝ),
    ← div_div, sum_div]
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => local_bound (v ω)) (by positivity)) ?_
  rw [← mul_sum, mul_div_assoc, mul_pow, mul_comm (r^2)]
  exact mul_le_mul_of_nonneg_left prev (sq_nonneg _)

variable {ι κ R : Type} [Fintype ι] [Fintype κ] [Fintype R]
  [DecidableEq ι] [DecidableEq κ]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
  {Y : κ → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]

/-- Repack the open coordinates as columns of spectator labels and rows
of active inputs. Rotate the active tensor independently at both ends. -/
def stage (A : Matrix (Word Y) (Word X) ℝ) (pack : R × Word X ≃ C)
    (s : Draw X × Draw Y) (b : C → ℝ) (p : R × Word Y) :=
  (twistBoth A s * Matrix.of (fun i j => b (pack (j,i)))) p.2 p.1

theorem stage_bound {t : ℝ} (A : Matrix (Word Y) (Word X) ℝ) (pack : R × Word X ≃ C)
    (h : energy A ≤ Fintype.card (Word X) * t^2) (b : C → ℝ) :
    (∑ s, ∑ i, (stage A pack s b i)^2) / (Fintype.card (Draw X × Draw Y) : ℝ)
      ≤ t^2 * ∑ c, (b c)^2 := by
  let B : Matrix (Word X) R ℝ := Matrix.of fun i j => b (pack (j,i))
  have hB : energy B = ∑ c, (b c)^2 := by
    rw [← pack.sum_comp (fun c => (b c)^2), Fintype.sum_prod_type]
    rfl
  have step (s : Draw X × Draw Y) : ∑ i, (stage A pack s b i)^2 = energy (twistBoth A s * B) := by
    rw [Fintype.sum_prod_type]
    rfl
  simp_rw [step]
  rw [propagate, hB]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Word X))).mpr
    (by rw [mul_comm]; exact h)

#print axioms stage_bound

inductive Kind
| ideal
| small
| rest

def gain (e : ℝ) : Kind → ℝ
| .ideal => 1
| .small => e
| .rest => 1+e

/-- A witness records the wiring and local energy tests, not a global
moment hypothesis. The indices count small-error and remaining tiles. -/
inductive Term (e scale : ℝ) :
    {Ω C : Type} → [Fintype Ω] → [Fintype C] → (Ω → C → ℝ) → ℕ → ℕ → Prop
  | start {D : Type} [Fintype D] (b : D → ℝ) (h : ∑ i, (b i)^2 ≤ scale^2) :
      Term e scale (fun _ : Unit => b) 0 0
  | apply {Ω C ι κ R : Type} [Fintype Ω] [Fintype C] [Fintype ι] [Fintype κ] [Fintype R]
      [DecidableEq ι] [DecidableEq κ]
      {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
      {Y : κ → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
      {v : Ω → C → ℝ} {j l : ℕ} (prev : Term e scale v j l)
      (d : Kind) (A : Matrix (Word Y) (Word X) ℝ) (pack : R × Word X ≃ C)
      (h : energy A ≤ Fintype.card (Word X) * (gain e d)^2) :
      Term e scale (fun w : Ω × (Draw X × Draw Y) => stage A pack w.2 (v w.1))
        (match d with | .small => j+1 | _ => j)
        (match d with | .rest => l+1 | _ => l)

theorem Term.moment {v : Ω → C → ℝ} {j l : ℕ} {e scale : ℝ}
    (h : Term e scale v j l) : Moment v (scale*e^j*(1+e)^l) := by
  induction h with
  | start b h => simpa [Moment] using h
  | apply prev d A pack h ih =>
    have hh := next_moment ih (stage A pack) (stage_bound A pack h)
    cases d <;> simp only [gain, pow_succ] at hh ⊢
    · simpa using hh
    · convert hh using 1
      ring
    · simpa only [mul_assoc] using hh

#print axioms Term.moment

theorem identity_start (D : Type) [Fintype D] [DecidableEq D] (e : ℝ) :
    Term e (Real.sqrt (Fintype.card D))
      (fun _ : Unit => fun p : D × D => (1 : Matrix D D ℝ) p.2 p.1) 0 0 := by
  apply Term.start
  rw [Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
  simp [Matrix.one_apply]

/-- Each input has exactly one signed completion, with no requirement that
different inputs have distinct output words. -/
theorem ideal_energy [DecidableEq E] (f : C → E) (s : C → ℝ) (hs : ∀ j, (s j)^2 = 1) :
    energy (Matrix.of fun i j => if i = f j then s j else 0) = Fintype.card C := by
  simp [energy, ite_pow, hs]

theorem tile_bounds {e : ℝ} (he : 0 ≤ e) (V L : Matrix E C ℝ)
    (ideal : energy V = Fintype.card C) (err : energy L ≤ e^2 * energy V) :
    energy L ≤ Fintype.card C * (gain e .small)^2 ∧
    energy (V-L) ≤ Fintype.card C * (gain e .rest)^2 := by
  rw [ideal, mul_comm] at err
  exact ⟨err, energy_sub V L he ideal.le err⟩

/-- A common draw for the entire expansion. Each term uses a fresh draw
per node, but different expansion terms need not be independent. -/
theorem network_discard [Nonempty Ω] {e a scale : ℝ} {n m : ℕ}
    (he : 0 ≤ e) (hs : 0 ≤ scale) (ha : alpha e < a) (hm : a*n ≤ m)
    (V : (j : ℕ) → Fin (n.choose j) → Ω → C → ℝ)
    (terms : ∀ j, j ≤ n → m ≤ j → ∀ k, Term e scale (V j k) j (n-j)) :
    ∃ ω, ∀ c, |discarded n m V ω c| ≤ scale * Real.exp (-((a-alpha e)*Real.log 2)*n) :=
  discard_entry he hs ha hm V (fun j hj hj' k => (terms j hj hj' k).moment)

#print axioms identity_start
#print axioms tile_bounds
#print axioms network_discard

/-- Two active tiles in sequence, with fresh draws but a common input.
Here the first is L and the second represents Y-L. -/
theorem two_steps {e : ℝ} (he : 0 ≤ e)
    (V L : Matrix (Word X) (Word X) ℝ) (hV : energy V = Fintype.card (Word X))
    (hL : energy L ≤ e^2 * energy V) :
    let D := Word X
    let idVec := fun p : D × D => (1 : Matrix D D ℝ) p.2 p.1
    Moment (fun w : (Unit × (Draw X × Draw X)) × (Draw X × Draw X) =>
      stage (V-L) (Equiv.refl (D × D)) w.2
        (stage L (Equiv.refl (D × D)) w.1.2 idVec))
      (Real.sqrt (Fintype.card D) * e * (1+e)) := by
  obtain ⟨hs,hr⟩ := tile_bounds he V L hV hL
  have h := (identity_start (Word X) e).apply .small L (Equiv.refl _) hs
  have hh := (h.apply .rest (V-L) (Equiv.refl _) hr).moment
  simpa only [Nat.zero_add, pow_one] using hh

#print axioms two_steps
end ATG.Signed
