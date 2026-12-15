import GeoFactor
import GeoPorts

/-! A word with β blocks on its own cut gives a factorization on
the common demand matrix with only one extra index for each label
not separated by that cut. No coefficient height is spent on routing. -/
noncomputable section
namespace ATG.Geo.Route
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I J β : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype β] {S : I → Finset ι} {a b : I → ι}
    {P : Cuts ι} {L : Finset ι} {t : I → ℕ} {n K m : ℕ}
    {B : ι → Type} [∀ i, Fintype (B i)] {Y : Tensor B}

theorem factor_word (ha : ∀ i, a i ∈ S i) (hb : ∀ i, b i ∈ S i)
    (o : Oriented P S a b) (pos : 0 < P.w L) (W : Blocks L Y β)
    (f : Maps (Axis (PairAxis a b t) n) B J)
    (bound : Bounded K f) (size : Fintype.card (Key B) ≤ 2^m) :
    ∃ F G : Rows t n → Ports S L t n × (J × β) → ℚ,
      (∀ u p, Height (Fintype.card ι*K + m) (F u p)) ∧
      (∀ v p, Height (Fintype.card ι*K + m) (G v p)) ∧
      ∀ u v, matrix a b (run f Y) u v = ∑ p, F u p * G v p := by
  let A := Rows t n × Ports S L t n
  let row (p : A) := input a b p.1 (fill p.2)
  let col (p : A) := input a b (fill p.2) p.1
  obtain ⟨F,G,hf,hg,eq⟩ := factor_mix row col W f bound size
  refine ⟨fun u p => if leftOK S L a b u p.1 then F (u,p.1) p.2 else 0,
    fun v p => if rightOK S L a b v p.1 then G (v,p.1) p.2 else 0,?_,?_,?_⟩
  · intro u p
    dsimp only
    split
    · exact hf _ _
    · exact Height.zero _
  · intro v p
    dsimp only
    split
    · exact hg _ _
    · exact Height.zero _
  · intro u v
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [sum_eq_single (route S L b u v)]
    · unfold matrix
      by_cases ok : live a b u v
      · obtain ⟨hl,hr⟩ := valid S L a b ok
        simp only [if_pos ok,if_pos hl,if_pos hr]
        rw [← eq]
        exact congrArg (run f Y) (split_input ha hb o pos hl hr).symm
      · rw [if_neg ok]
        symm
        refine sum_eq_zero fun q _ => ?_
        split
        · rename_i hl
          rw [if_neg (fun hr => ok (is_live o pos hl hr)),mul_zero]
        · rw [zero_mul]
    · intro h _ ne
      refine sum_eq_zero fun q _ => ?_
      split
      · rename_i hl
        rw [if_neg (fun hr => ne (unique hl hr)),mul_zero]
      · rw [zero_mul]
    · simp

omit [Fintype I] [DecidableEq I] in
/-- Linearity lets each supply word retain its own cut. -/
theorem matrix_sum {D : Type} [Fintype D]
    (f : Maps (Axis (PairAxis a b t) n) B J) (Y : Tensor B) (parts : D → Tensor B)
    (e : ∀ y, Y y = ∑ w, parts w y) (u v : Rows t n) :
    matrix a b (run f Y) u v = ∑ w, matrix a b (run f (parts w)) u v := by
  by_cases ok : live a b u v
  · simp only [matrix,if_pos ok,run,e,mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  · simp [matrix,ok]

#print axioms factor_word
#print axioms matrix_sum
end ATG.Geo.Route
