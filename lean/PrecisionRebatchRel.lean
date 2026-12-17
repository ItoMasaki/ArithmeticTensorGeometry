import PrecisionRebatch

/-! Transfer a modular comparison through exact regrouping of words.
The target and supply reindexing maps are local and can depend on the
word length. The copy exponent absorbs the change in length. -/
namespace ATG.Precision
open ATG.ModOrder Finset Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Selections on both sides of a comparison can change the length of
the test from n*r to n for a fixed positive r. -/
theorem rebatch_rel {X Y U V : Based ι} {r : ℕ} (hr : 0 < r) (rel : X ≤ Y)
    (left : ∀ n, ∃ d : ∀ i, Axis U.axis n i → Axis X.axis (n*r) i,
      ∀ u, power U.entries n u = power X.entries (n*r) (fun i => d i (u i)))
    (right : ∀ᶠ n in atTop, ∃ e : ∀ i, Axis Y.axis (n*r) i → Axis V.axis n i,
      ∀ y, power Y.entries (n*r) y = power V.entries n (fun i => e i (y i))) : U ≤ V := by
  refine ⟨U.dyadic,V.dyadic,?_⟩
  intro s hs c hc
  obtain ⟨K,tests⟩ := rel.2.2 (s*r) (by positivity) c hc
  let B := ∑ i, Fintype.card (Y.axis i)
  have large : Tendsto (fun n : ℕ => n*r) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hr) tendsto_id
  refine ⟨(K+B)*r,?_⟩
  filter_upwards [right,large.eventually tests] with n code test
  obtain ⟨e,he⟩ := code
  obtain ⟨d,hd⟩ := left n
  obtain ⟨J,_,f,card,hf,acc⟩ := test
  let g : Maps (Axis U.axis n) (Axis Y.axis (n*r)) J :=
    fun i j u => f i j (d i u)
  let h : Maps (Axis Y.axis (n*r)) (Axis V.axis n) Unit :=
    fun i j y => identity (Axis V.axis n) i j (e i y)
  have gh : Bounded (K*(n*r)) g := fun i j u => hf i j (d i u)
  have hh : Bounded 0 h := fun i j y => bounded_identity (Axis V.axis n) i j (e i y)
  have exact_h : run h (power V.entries n) = power Y.entries (n*r) := by
    funext y
    rw [he]
    exact congrFun (run_identity (power V.entries n)) (fun i => e i (y i))
  refine ⟨J × Unit,inferInstance,compose g h,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_unit,mul_one]
    apply (Nat.pow_le_pow_iff_left hr.ne').mp
    rwa [← pow_mul,← pow_mul]
  · have bh := gh.compose_maps hh (axis_size Y.axis (n*r))
    rw [mul_assoc,mul_comm r n,add_mul]
    rwa [add_zero] at bh
  · rw [run_compose,exact_h]
    intro u
    rw [hd]
    exact acc.mono (Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right n hr)) _

omit [Fintype ι] in
theorem unbatch_words {I : Type} [Fintype I] [DecidableEq I]
    (S : I → Finset ι) (t : I → ℕ) (r n : ℕ) :
    ∃ d : ∀ i, Axis (target S (fun p => t p * r)).axis n i → Axis (target S t).axis (n*r) i,
      ∀ u, power (target S (fun p => t p * r)).entries n u =
        power (target S t).entries (n*r) (fun i => d i (u i)) := by
  obtain ⟨f,eq⟩ := target_unbatch S t r
  let d (i : ι) (v : Axis (target S (fun p => t p * r)).axis n i) (j : Fin (n*r)) :=
    f i (v (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
  refine ⟨d,fun u => ?_⟩
  simp only [power,eq]
  rw [← Fintype.prod_prod_type']
  apply Fintype.prod_equiv finProdFinEquiv
  intro j
  simp only [d,Equiv.symm_apply_apply]

#print axioms rebatch_rel
#print axioms unbatch_words
end ATG.Precision
