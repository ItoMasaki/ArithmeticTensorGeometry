import LiftBatch
import LiftRetain
import LiftReal
import LiftCount
import LiftError
import LiftHigh

/-! Repeat a single approximation block, including all retained words,
their local maps and the sum of the discarded errors. This works with
no density hypothesis on the subsequence of available lengths. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Filter

variable {ι K : Type} [RCLike K] [Fintype ι] [DecidableEq ι]
  {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  {Y : Tensor B} {X : Tensor A}

/-- Exact restrictions of all powers, before any coefficient bounds.
The same copy count works for all positive powers. -/
def ConstantCopies (Y : Tensor B) (Z : Data K A) : Prop :=
  ∃ M : ℕ, ∀ a : ℕ, 0 < a →
    ∃ (J : Type) (_ : Fintype J) (f : Local K (Axis A a) (Axis B a) J),
      Fintype.card J ≤ M ∧ runK f (power Y a) = powK Z a

omit [∀ i, Fintype (A i)] in
theorem ConstantCopies.zero (Y : Tensor B) : ConstantCopies Y (0 : Data K A) := by
  refine ⟨0,fun a ha => ⟨Empty,inferInstance,(fun _ (j : Empty) _ _ => j.elim : Local K (Axis A a) (Axis B a) Empty),by simp,?_⟩⟩
  funext x
  simp [runK,powK,ha.ne']

theorem ConstantCopies.bounded {Z : Data K A} (cert : ConstantCopies Y Z) :
    ∃ L H : ℕ, ∀ b : ℕ, Rep (power Y b) (powK Z b) (2^(L+b)) (H*(b+1)) := by
  obtain ⟨M,proof⟩ := cert
  apply uniform_batch
  refine ⟨M+1,fun a => ?_⟩
  rcases eq_zero_or_pos a with rfl | ha
  · exact ⟨0,(Rep.zero_power Y Z).mono (by omega) le_rfl⟩
  obtain ⟨J,_,f,size,eq⟩ := proof a ha
  let w : (Σ i, J × Axis A a i × Axis B a i) → ℝ :=
    fun p => ‖f p.1 p.2.1 p.2.2.1 p.2.2.2‖
  obtain ⟨C,hC⟩ := (Set.finite_range w).bddAbove
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  exact ⟨h,J,inferInstance,f,size.trans (Nat.le_succ _),
    fun i j x y => (hC (Set.mem_range_self (f := w) ⟨i,j,x,y⟩)).trans hh.le,eq⟩

/-- In the first case the discarded tail is small. In the second it
is divisible. The choice of case is per block, not per coordinate. -/
def TailOK {n : ℕ} (Z E : Data K (Axis A n)) (c D : ℕ) : Prop :=
  ((∀ u, ‖Z u‖ ≤ 2) ∧ (∀ u, ‖E u‖ ≤ ((2:ℝ)^((c+2)*D*n))⁻¹)) ∨
  ((∀ u, ∃ z : ℤ, Z u = z) ∧ (∀ u, ∃ z : ℤ, E u = (2:K)^(c*D*n)*z))

variable [Nonempty ι]

theorem repeat_block {n r c : ℕ} {Z E : Data K (Axis A n)}
    (unit : ∃ y, Y y = 1) (hr : 0 < r) (hn : 4*r ≤ n)
    (cert : ConstantCopies (power Y n) Z)
    (eq : ∀ u, (power X n u : K) = Z u + E u)
    (good : TailOK Z E c (cutoff (∑ i, Fintype.card (A i)) r)) :
    ∃ L, ∀ᶠ b : ℕ in atTop, Presentation X Y r c L (n*b) := by
  let d := ∑ i, Fintype.card (A i)
  have hD := cutoff_pos d hr
  obtain ⟨L,H,batch⟩ := cert.bounded
  obtain ⟨G,hG⟩ := data_bound E
  refine ⟨G+H*2,?_⟩
  filter_upwards [eventually_ge_atTop (L + Fintype.card ι),
    eventually_ge_atTop 1] with b hb hb'
  have assembled := rep_retained_bounded (power_unit unit n) (key_size A n) hG batch
    b (b / cutoff d r)
  have hp : 0 < n := by omega
  apply (Rep.flatten (n := n) (b := b) (A := A) assembled).presentation
    (copy_budget d hr hn hb) (height_budget G H hp hb')
  intro x
  rcases good with ⟨hz,small⟩ | ⟨hz,high⟩
  · refine ⟨0, ?_⟩
    rw [Int.cast_zero,mul_zero,sub_zero]
    exact retained_error hp hD eq hz small b x
  · obtain ⟨z,h⟩ := retained_high hD eq hz high b x
    refine ⟨z, ?_⟩
    rw [h,norm_zero]
    positivity

/-- The hypotheses ask for only one adequate block per pair of rates.
The block, the copy bound and the coefficient bound may depend on both. -/
theorem from_blocks (unit : ∃ y, Y y = 1)
    (blocks : ∀ r c : ℕ, 0 < r → 0 < c →
      ∃ (n : ℕ) (Z E : Data K (Axis A n)), 4*r ≤ n ∧ ConstantCopies (power Y n) Z ∧
        (∀ u, (power X n u : K) = Z u + E u) ∧
        TailOK Z E c (cutoff (∑ i, Fintype.card (A i)) r)) :
    RealBlocks X Y := by
  intro r hr c hc
  obtain ⟨n,Z,E,hn,cert,eq,good⟩ := blocks r c hr hc
  obtain ⟨L,hL⟩ := repeat_block unit hr hn cert eq good
  exact ⟨n,L,by omega,hL⟩

#print axioms ConstantCopies.zero
#print axioms ConstantCopies.bounded
#print axioms repeat_block
#print axioms from_blocks
end ATG.Lift
