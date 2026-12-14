import LiftSharedWhole

/-! Explicit histories with multiplicities. No output key, matrix entry
or test for a zero digit occurs in enumeration. -/
noncomputable section
namespace ATG.Shared
open ATG.Radix Finset

inductive Route (I P : Type) where
  | stop (pending : Finset I) (d : ℤ)
  | step (t q : Finset I) (p : P) (tail : Route I P)

def gather {α β : Type} (s : Finset α) (f : α → List β) := s.toList.flatMap f

theorem sum_gather {α β : Type} (s : Finset α) (f : α → List β) (w : β → ℝ) :
    ((gather s f).map w).sum = ∑ a ∈ s, ((f a).map w).sum := by
  rw [← sum_map_toList]
  unfold gather
  induction s.toList with
  | nil => simp
  | cons a l ih => simp [ih]

namespace Schedule
variable {I P : Type} (S : Schedule P)

def read (v : Values I P) (N : I → ℝ) : Route I P → ℝ
  | .stop s d => (S.D : ℝ)^d * ∏ i ∈ s, N i
  | .step t q p tail => (v t q p : ℝ) * read v N tail

theorem sum_step (v : Values I P) (N : I → ℝ) (l : List (Route I P)) (t q : Finset I) (p : P) :
    ((l.map (Route.step t q p)).map (S.read v N)).sum =
      (v t q p : ℝ) * (l.map (S.read v N)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,read,ih,mul_add]

variable [DecidableEq I] [Fintype P]

def routes : ℕ → Finset I → ℤ → List (Route I P)
  | 0, s, d => [.stop s d]
  | g+1, s, d =>
    if s.card ≤ S.cut then [.stop s d]
    else if d < ((S.M+S.h*(S.r-1) : ℕ) : ℤ) then []
    else gather s.powerset fun t => if t.card < S.r then [] else
      gather (s \ t).powerset fun q => gather univ fun p =>
        (routes g ((s \ t) \ q) (d+S.e p)).map (Route.step t q p)

def initialRoutes (g : ℕ) (s : Finset I) (d : ℤ) :=
  gather s.powerset fun t => gather univ fun p =>
    (S.routes g (s \ t) (d+S.e p)).map (Route.step ∅ t p)

theorem replay (v : Values I P) (N : I → ℝ) (g : ℕ) (s : Finset I) (d : ℤ) :
    ((S.routes g s d).map (S.read v N)).sum = S.walk v N g s d := by
  induction g generalizing s d with
  | zero => simp [routes,read,walk]
  | succ g ih =>
    rw [routes,walk]
    split
    · simp [read]
    split
    · simp
    rw [sum_gather]
    refine sum_congr rfl fun t _ => ?_
    split
    · simp
    simp only [sum_gather,sum_step,ih]

theorem replay_initial (v : Values I P) (N : I → ℝ) (g : ℕ) (s : Finset I) (d : ℤ) :
    ((S.initialRoutes g s d).map (S.read v N)).sum = S.start v N g s d := by
  simp only [initialRoutes,sum_gather,sum_step,replay,start]

variable [Fintype I]

def histories (I : Type) [Fintype I] [DecidableEq I] (Q g : ℕ) :=
  gather (survivors I S.M Q) fun p =>
    (S.initialRoutes g (activePos p)ᶜ (degree Q p)).map (Prod.mk p)

def replayTerm (hd : 2 ≤ S.D) (v : Values I P) (N : I → ℝ) (Z T : I → ℤ)
    (a : (I → Fin (S.M+2)) × Route I P) : ℝ :=
  (∏ i ∈ activePos a.1, (coeff (Z i) (digit hd S.M (T i)) (a.1 i) : ℝ)) *
    S.read v N a.2

theorem replay_all (hd : 2 ≤ S.D) (Q g : ℕ) (v : Values I P) (N : I → ℝ) (Z T : I → ℤ) :
    ((S.histories I Q g).map (S.replayTerm hd v N Z T)).sum = S.whole hd Q g v N Z T := by
  rw [histories,sum_gather,whole]
  refine sum_congr rfl fun p _ => ?_
  rw [← replay_initial]
  induction S.initialRoutes g (activePos p)ᶜ (degree Q p) with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add,replayTerm]

#print axioms replay_all
end Schedule
end ATG.Shared
