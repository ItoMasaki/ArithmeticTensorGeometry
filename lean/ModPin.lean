import ModTrans

/-! Recover a comparison on a shorter tensor power. Fix each deleted
output coordinate to an entry equal to one, and use the deleted input
word as one additional shared copy index. Only one local map pays for
its dyadic coefficient. -/
noncomputable section
namespace ATG.ModOrder
open Finset

variable {ι : Type} {A B : ι → Type} {J : Type} {n l : ℕ}

def appendKeys (B : ι → Type) (n l : ℕ) :
    Key (Axis B n) × Key (Axis B l) ≃ Key (Axis B (n+l)) where
  toFun p i := Fin.append (p.1 i) (p.2 i)
  invFun y := (fun i k => y i (Fin.castAdd l k), fun i k => y i (Fin.natAdd n k))
  left_inv p := by simp
  right_inv y := by simp [Fin.append_castAdd_natAdd]

theorem power_append (Y : Tensor B) (u : Key (Axis B n)) (v : Key (Axis B l)) :
    power Y (n+l) (appendKeys B n l (u,v)) = power Y n u * power Y l v := by
  unfold power
  rw [Fin.prod_univ_add]
  simp [appendKeys]

def pinned (x₀ : Key A) (x : Key (Axis A n)) (l : ℕ) : Key (Axis A (n+l)) :=
  appendKeys A n l (x,fun i _ => x₀ i)

theorem power_pinned {X : Tensor A} {x₀ : Key A} (hx : X x₀ = 1)
    (x : Key (Axis A n)) (l : ℕ) :
    power X (n+l) (pinned x₀ x l) = power X n x := by
  rw [pinned,power_append]
  have one : power X l (fun i _ => x₀ i) = 1 :=
    prod_eq_one fun _ _ => hx
  rw [one,mul_one]

variable [DecidableEq ι]

def pinMaps (f : Maps (Axis A (n+l)) (Axis B (n+l)) J)
    (Y : Tensor B) (x₀ : Key A) (i₀ : ι) : Maps (Axis A n) (Axis B n) (J × Key (Axis B l)) :=
  fun i p x y => f i p.1 (Fin.append x (fun _ => x₀ i)) (Fin.append y (p.2 i)) *
    (if i = i₀ then power Y l p.2 else 1)

theorem bounded_pin {Y : Tensor B} {f : Maps (Axis A (n+l)) (Axis B (n+l)) J}
    {a h : ℕ} (i₀ : ι) (x₀ : Key A) (hy : ∀ y, Height h (Y y)) (hf : Bounded a f) :
    Bounded (a+l*h) (pinMaps (n := n) (l := l) f Y x₀ i₀) := by
  intro i p x y
  unfold pinMaps
  apply Height.mul (hf _ _ _ _)
  split
  · have hh := Height.prod fun k : Fin l => hy (fun i => p.2 i k)
    rw [Fintype.card_fin] at hh
    exact hh
  · exact Height.one _

variable [Fintype ι] [∀ i, Fintype (B i)] [Fintype J]

theorem run_pin (f : Maps (Axis A (n+l)) (Axis B (n+l)) J) (Y : Tensor B)
    (x₀ : Key A) (i₀ : ι) (x : Key (Axis A n)) :
    run (pinMaps (n := n) (l := l) f Y x₀ i₀) (power Y n) x =
      run f (power Y (n+l)) (pinned x₀ x l) := by
  unfold run
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (appendKeys B n l)
  rintro ⟨u,v⟩
  rw [power_append]
  simp only [pinMaps,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
  rw [mul_assoc,mul_comm (power Y l v)]
  rfl

theorem pin_witness {X : Tensor A} {Y : Tensor B}
    {f : Maps (Axis A (n+l)) (Axis B (n+l)) J} {a h q : ℕ}
    (i₀ : ι) (x₀ : Key A) (hx : X x₀ = 1) (hy : ∀ y, Height h (Y y))
    (hf : Bounded a f) (acc : Accuracy q (power X (n+l)) (run f (power Y (n+l)))) :
    ∃ g : Maps (Axis A n) (Axis B n) (J × Key (Axis B l)),
      Bounded (a+l*h) g ∧ Accuracy q (power X n) (run g (power Y n)) := by
  refine ⟨pinMaps f Y x₀ i₀,bounded_pin i₀ x₀ hy hf,?_⟩
  intro x
  rw [run_pin, ← power_pinned hx x l]
  exact acc _

#print axioms power_append
#print axioms power_pinned
#print axioms bounded_pin
#print axioms run_pin
#print axioms pin_witness
end ATG.ModOrder
