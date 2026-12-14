import LiftPack
import LiftSum
import PrecisionBranch

/-! Encode choices of a divisible-error expansion by the generation of
first processing, with a route flag and an unfinished-position bit. The
selector absorbs the only exponential factor depending on the denominator.
Other data, such as the initial high digits, are external to this history. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset

variable {b R n h j k s : ℕ}

/-- The initial group and at most R returns. Positions absent from all
groups have not yet been processed. A route through Z is recorded only
when the corresponding position has been processed. -/
@[ext] structure History (b R : ℕ) where
  groups : Fin (R+1) → Finset (Fin b)
  fresh : Set.PairwiseDisjoint Set.univ groups
  viaZ : Finset (Fin b)
  used : ∀ i ∈ viaZ, ∃ g, i ∈ groups g
  pending : Finset (Fin b)

abbrev HistoryCode (b R : ℕ) := Fin b → Bool × Fin (2*R+3)

namespace History

private def symbol (p : History b R) (i : Fin b) : Option (Fin (R+1) × Bool) :=
  if a : ∃ g, i ∈ p.groups g then some (a.choose, decide (i ∈ p.viaZ)) else none

private theorem symbol_iff (p : History b R) (i : Fin b) (g : Fin (R+1)) (z : Bool) :
    symbol p i = some (g,z) ↔ i ∈ p.groups g ∧ decide (i ∈ p.viaZ) = z := by
  unfold symbol
  split
  · rename_i a
    have eq : a.choose = g ↔ i ∈ p.groups g := by
      refine ⟨fun e => e ▸ a.choose_spec, fun hi => ?_⟩
      exact p.fresh.elim (Set.mem_univ _) (Set.mem_univ _)
        fun hd => disjoint_left.mp hd a.choose_spec hi
    simp only [Option.some.injEq, Prod.mk.injEq, eq]
  · rename_i a
    simp [show i ∉ p.groups g from fun hi => a ⟨g,hi⟩]

private def index (R : ℕ) : Option (Fin (R+1) × Bool) ≃ Fin (2*R+3) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega)

def encode (p : History b R) : HistoryCode b R :=
  fun i => (decide (i ∈ p.pending), index R (symbol p i))

theorem encode_injective : Function.Injective (encode (b := b) (R := R)) := by
  intro p q he
  have same (i) : symbol p i = symbol q i :=
    (index R).injective (congrArg Prod.snd (congrFun he i))
  have test (i g z) : (i ∈ p.groups g ∧ decide (i ∈ p.viaZ) = z) ↔
      (i ∈ q.groups g ∧ decide (i ∈ q.viaZ) = z) := by
    rw [← symbol_iff, ← symbol_iff, same]
  apply History.ext
  · funext g
    ext i
    exact ⟨fun hi => ((test i g _).mp ⟨hi,rfl⟩).1, fun hi => ((test i g _).mpr ⟨hi,rfl⟩).1⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨g,hg⟩ := p.used i hi
      exact of_decide_eq_true ((test i g true).mp ⟨hg,decide_eq_true hi⟩).2
    · intro hi
      obtain ⟨g,hg⟩ := q.used i hi
      exact of_decide_eq_true ((test i g true).mpr ⟨hg,decide_eq_true hi⟩).2
  · ext i
    have e : decide (i ∈ p.pending) = decide (i ∈ q.pending) :=
      congrArg Prod.fst (congrFun he i)
    simpa using e

def embedding : History b R ↪ HistoryCode b R := ⟨encode,encode_injective⟩

instance : Fintype (History b R) := Fintype.ofInjective encode encode_injective

end History

/-- At the limsup boundary even k = 0 is allowed. The small excess
over the selector budget is charged to the ordinary copy budget. -/
theorem selector_slack {r : ℕ} (hr : 0 < r)
    (sel : bits (2+h) ≤ ((k:ℝ) + 1/(8*r:ℝ))*n) :
    ∃ s : ℕ, 2+h ≤ 2^(k*n+s+1) ∧ s*(8*r) ≤ n := by
  let s := n/(8*r)
  refine ⟨s, ?_, Nat.div_mul_le_self _ _⟩
  have hi : (n:ℝ) < (s+1)*(8*r:ℝ) := by
    exact_mod_cast (show n < (s+1)*(8*r) by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity))
  have extra : 1/(8*r:ℝ)*n ≤ s+1 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    exact hi.le
  have cost : bits (2+h) ≤ ((k*n+s+1 : ℕ) : ℝ) := by
    push_cast
    rw [add_mul] at sel
    linarith
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply Real.log_le_log_iff (by positivity) (by positivity) |>.mp
  rw [Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp cost

/-- The extra s bits per block can be paid for with direct copies. -/
theorem history_count (hn : 0 < n) (sel : 2+h ≤ 2^(k*n+s+1)) :
    Fintype.card (HistoryCode b (Branch.generations n h j)) ≤
      2^(k*(n*b)) * 2^((6+j+s)*b) := by
  have hg := (Branch.budget hn h j).2
  have coef : 19+16*j ≤ (2:ℕ)^(5+j) := by
    rw [pow_add]
    norm_num
    have := Nat.lt_two_pow_self (n := j)
    omega
  have size : 2*(2*Branch.generations n h j + 3) ≤ 2^(k*n + (6+j+s)) := by
    calc
      _ ≤ (2+h)*(19+16*j) := by nlinarith only [hg, Nat.zero_le h]
      _ ≤ 2^(k*n+s+1)*2^(5+j) := Nat.mul_le_mul sel coef
      _ = _ := by rw [← pow_add]; congr 1; omega
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fin, ← pow_add, ← Nat.mul_assoc, ← Nat.add_mul, pow_mul]
  exact Nat.pow_le_pow_left size _

#print axioms History.encode_injective
#print axioms selector_slack
#print axioms history_count

variable {ι I K T : Type} [Fintype I] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [Fintype T] {S : I → Finset ι} {x : I → ℕ} {A : ι → Type}
    {U : T → Data K A} {M H : ℕ}

private theorem pack_card {C : ℕ}
    (count : Fintype.card T ≤ 2^(k*(n*b)) * 2^(C*b))
    (reps : ∀ t, Rep (power (supply S x 0).entries (n*b)) (U t) M H) :
    Rep (power (supply S x k).entries (n*b)) (fun u => ∑ t, U t u)
      (M*2^(C*b)) H := by
  apply (Rep.sum reps).pack
  exact (Nat.mul_le_mul_right M count).trans (le_of_eq (by ring))

/-- With T the whole history type the code is History.embedding.
Subfamilies and other injectively encoded history indices work too. -/
theorem Rep.pack_history (hn : 0 < n) (sel : 2+h ≤ 2^(k*n+s+1))
    (code : T ↪ HistoryCode b (Branch.generations n h j))
    (reps : ∀ t, Rep (power (supply S x 0).entries (n*b)) (U t) M H) :
    Rep (power (supply S x k).entries (n*b)) (fun u => ∑ t, U t u)
      (M*2^((6+j+s)*b)) H :=
  pack_card ((Fintype.card_le_of_embedding code).trans (history_count hn sel)) reps

/-- An extra marker for the stopping generation (or the end) costs
at most one bit per block once b is large for the fixed parameters. -/
theorem partial_history_count (hn : 0 < n) (sel : 2+h ≤ 2^(k*n+s+1))
    (hb : Branch.generations n h j + 2 ≤ 2^b) :
    Fintype.card (History b (Branch.generations n h j) × Fin (Branch.generations n h j + 2)) ≤
      2^(k*(n*b)) * 2^((7+j+s)*b) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have count := (Fintype.card_le_of_embedding (History.embedding
    (b := b) (R := Branch.generations n h j))).trans (history_count hn sel)
  refine (Nat.mul_le_mul count hb).trans_eq ?_
  rw [mul_assoc, ← pow_add, show (6+j+s)*b + b = (7+j+s)*b by ring]

theorem Rep.pack_partial_history (hn : 0 < n) (sel : 2+h ≤ 2^(k*n+s+1))
    (hb : Branch.generations n h j + 2 ≤ 2^b)
    (code : T ↪ History b (Branch.generations n h j) × Fin (Branch.generations n h j + 2))
    (reps : ∀ t, Rep (power (supply S x 0).entries (n*b)) (U t) M H) :
    Rep (power (supply S x k).entries (n*b)) (fun u => ∑ t, U t u)
      (M*2^((7+j+s)*b)) H :=
  pack_card ((Fintype.card_le_of_embedding code).trans (partial_history_count hn sel hb)) reps

#print axioms Rep.pack_history
#print axioms partial_history_count
#print axioms Rep.pack_partial_history
end ATG.Lift
