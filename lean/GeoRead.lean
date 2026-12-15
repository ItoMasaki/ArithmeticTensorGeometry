import GeoLineEnds

/-! A single matrix view of the demand, independent of the cut used
to factor any particular supply word. A coincident pair contributes
a formal identity factor on both sides of the comparison. -/
noncomputable section
namespace ATG.Geo.Route
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [DecidableEq ι] (a b : I → ι) (t : I → ℕ)

abbrev Letter := (i : I) → Fin (2^t i)
abbrev Rows (n : ℕ) := Fin n → Letter t
abbrev PairAxis := Readings (fun i => {a i,b i}) (fun i => 2^t i)

def read (u v : Letter t) : Key (PairAxis a b t) :=
  fun s i _ => if s = a i then u i else v i

def compatible {t : I → ℕ} (u v : Letter t) : Prop := ∀ i, a i = b i → u i = v i

variable {t} {n : ℕ}

def input (u v : Rows t n) : Key (Axis (PairAxis a b t) n) :=
  fun s j => read a b t (u j) (v j) s

def live (u v : Rows t n) : Prop := ∀ j, compatible a b (u j) (v j)

def matrix (Y : Tensor (Axis (PairAxis a b t) n)) (u v : Rows t n) : ℚ :=
  if live a b u v then Y (input a b u v) else 0

variable [Fintype I] [DecidableEq I]

omit [DecidableEq ι] in
theorem card_rows (t : I → ℕ) (n : ℕ) :
    Fintype.card (Rows t n) = (2^(∑ i, t i))^n := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_pi]
  simp only [Fintype.card_fin,prod_pow_eq_pow_sum]

private theorem entry {u v : Letter t} (ok : compatible a b u v) :
    (target (fun i => {a i,b i}) t).entries (read a b t u v) =
      if u = v then 1 else 0 := by
  have iff : Agree (fun i => {a i,b i}) (fun i => 2^t i) (read a b t u v) ↔ u = v := by
    constructor
    · intro same
      funext i
      by_cases eq : a i = b i
      · exact ok i eq
      simpa [read, Ne.symm eq] using same i (a i) (b i) (by simp) (by simp)
    · rintro rfl i s r hs hr
      simp [read]
  change (if Agree _ _ _ then _ else _) = _
  simp only [iff]

theorem identity (u v : Rows t n) :
    matrix a b (power (target (fun i => {a i,b i}) t).entries n) u v =
      if u = v then 1 else 0 := by
  unfold matrix
  by_cases h : live a b u v
  · rw [if_pos h]
    change (∏ j, (target (fun i => {a i,b i}) t).entries
      (read a b t (u j) (v j))) = _
    simp_rw [fun j => entry a b (h j)]
    by_cases e : u = v
    · simp [e]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    rw [if_neg e]
    exact prod_eq_zero (mem_univ j) (if_neg hj)
  · have ne : u ≠ v := fun eq => h (fun _ _ _ => by rw [eq])
    rw [if_neg h,if_neg ne]

theorem near {q : ℕ} {Y : Tensor (Axis (PairAxis a b t) n)}
    (acc : Accuracy q (power (target (fun i => {a i,b i}) t).entries n) Y)
    (u v : Rows t n) :
    Close q (if u = v then 1 else 0) (matrix a b Y u v) := by
  rw [← identity a b u v]
  unfold matrix
  split
  · exact acc _
  · exact ⟨0,0,High.zero _,Low.zero _,by simp⟩

#print axioms identity
#print axioms near
end ATG.Geo.Route
