import LiftPlanes

/-! Certificates for finite expansions. Each recorded leaf retains exactly
its signed exponent, integral coefficient and unresolved positions. -/
noncomputable section
namespace ATG.Radix
open Finset

variable {I J : Type} {D M h : ℕ} {s : Finset I} {d : ℤ}

structure Leaf (I : Type) where
  d : ℤ
  u : ℤ
  pending : Finset I

structure Budget (I : Type) where
  D : ℕ
  M : ℕ
  cut : ℕ
  lo : ℤ
  hi : ℤ
  cap : ℝ
  N : I → ℝ

namespace Budget
variable (B : Budget I)

def term (d u : ℤ) (s : Finset I) : ℝ := (B.D : ℝ)^d * u * ∏ i ∈ s, B.N i

def valid (l : Leaf I) : Prop :=
  B.lo ≤ l.d ∧ l.d ≤ B.hi ∧ |(l.u : ℝ)| ≤ B.cap ∧ l.pending.card ≤ B.cut

def eval (l : Leaf I) := B.term l.d l.u l.pending

def Cert (x ε : ℝ) : Prop :=
  ∃ (z : ℤ) (ls : List (Leaf I)), (∀ l ∈ ls, B.valid l) ∧
    |x - ((B.D : ℝ)^B.M * z + (ls.map B.eval).sum)| ≤ ε

variable {B} {x y ε δ : ℝ}

theorem lattice (z : ℤ) : B.Cert ((B.D : ℝ)^B.M * z) 0 :=
  ⟨z,[],by simp,by simp⟩

theorem drop (hx : |x| ≤ ε) : B.Cert x ε :=
  ⟨0,[],by simp,by simpa using hx⟩

theorem keep {u : ℤ} (hl : B.lo ≤ d) (hh : d ≤ B.hi) (hu : |(u : ℝ)| ≤ B.cap)
    (hs : s.card ≤ B.cut) : B.Cert (B.term d u s) 0 :=
  ⟨0,[⟨d,u,s⟩],by simpa [valid] using And.intro hl ⟨hh,hu,hs⟩,by simp [eval]⟩

theorem Cert.mono (a : B.Cert x ε) (le : ε ≤ δ) : B.Cert x δ := by
  obtain ⟨z,l,h,e⟩ := a
  exact ⟨z,l,h,e.trans le⟩

theorem Cert.round (a : B.Cert y ε) (e : |x-y| ≤ δ) : B.Cert x (δ+ε) := by
  obtain ⟨z,l,h,h'⟩ := a
  exact ⟨z,l,h,(abs_sub_le _ y _).trans (add_le_add e h')⟩

theorem Cert.add (a : B.Cert x ε) (b : B.Cert y δ) : B.Cert (x+y) (ε+δ) := by
  obtain ⟨z,l,h,e⟩ := a
  obtain ⟨w,k,g,f⟩ := b
  refine ⟨z+w,l++k,fun t ht => (List.mem_append.mp ht).elim (h t) (g t),?_⟩
  rw [Int.cast_add,mul_add,List.map_append,List.sum_append,add_add_add_comm
    ((B.D : ℝ)^B.M * z),add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add e f)

theorem certSum (t : Finset J) (f : J → ℝ) (ok : ∀ i ∈ t, B.Cert (f i) ε) :
    B.Cert (∑ i ∈ t, f i) (t.card * ε) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (lattice (B := B) 0)
  | @insert i t hi ih =>
    rw [sum_insert hi,card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (_ * ε)]
    exact (ok i (mem_insert_self _ _)).add (ih fun j hj => ok j (mem_insert_of_mem hj))

end Budget

theorem absorb (A : I → ℝ) (Z : I → ℤ) (ha : ∀ i, ∃ v : ℤ, (D : ℝ)^h * A i = v)
    (t q : Finset I) (u : ℤ) (cost : ((M + h*t.card : ℕ) : ℤ) ≤ d) :
    ∃ z : ℤ, (D : ℝ)^d * u * ((∏ i ∈ t, -A i) * ∏ i ∈ q, (Z i : ℝ)) =
      (D : ℝ)^M * z := by
  choose v hv using ha
  have hp : (D : ℝ)^(h*t.card) * (∏ i ∈ t, -A i) = ↑(∏ i ∈ t, -v i) := by
    rw [pow_mul,← prod_const,← prod_mul_distrib,Int.cast_prod]
    exact prod_congr rfl fun i _ => by simp [hv]
  let k := (d - ↑(M + h*t.card)).toNat
  have eq : d = ((M + h*t.card + k : ℕ) : ℤ) := by unfold k; omega
  refine ⟨(D : ℤ)^k * u * (∏ i ∈ t, -v i) * ∏ i ∈ q, Z i, ?_⟩
  rw [eq,zpow_natCast,pow_add,pow_add,Int.cast_mul,Int.cast_mul,← hp]
  push_cast
  ring

/-- The group may be a signed product, or the value of a local contraction.
The unscaled integer bound and upper exponent are separate from precision. -/
structure Group (D : ℕ) (P : Type) [Fintype P] (a : ℝ) (low high : ℕ) (U ε : ℝ) where
  e : P → ℤ
  v : P → ℤ
  bounds : ∀ p, -(low : ℤ) ≤ e p ∧ e p ≤ high
  size : ∀ p, |(v p : ℝ)| ≤ U
  error : |a - ∑ p, (D : ℝ)^e p * (v p : ℝ)| ≤ ε

#print axioms absorb
#print axioms Budget.certSum
end ATG.Radix
