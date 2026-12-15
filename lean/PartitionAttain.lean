import PartitionBounded
import GeoLabels
import GeoPower

/-! The fixed-cut upper bound remains feasible at every height and
precision. The crossing words index exact products of height zero. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Geo ATG.Precision Finset

theorem target_attain {I : Type} [Fintype I] [DecidableEq I]
    (S : I → Finset (Fin 4)) (t : I → ℕ) {L : Finset (Fin 4)} (hc : L ∈ cuts) (n h q : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (Y : Tensor (Axis (target S t).axis n)),
      BoundedPartition Y (fun _ : J => L) h ∧ Accuracy q (power (target S t).entries n) Y ∧
      Fintype.card J = 2^(cutBits S t L * n) := by
  obtain ⟨α,_,_,card,_,⟨blocks⟩⟩ := label_blocks L S t
  let W := blocks.words n
  let z : Key (Axis (target S t).axis n) := fun _ _ _ _ => ⟨0,by positivity⟩
  refine ⟨Fin n → α,inferInstance,power (target S t).entries n,?_,?_,?_⟩
  · refine ⟨fun _ => hc,fun j x => W.left (mix L x z) j,fun j x => W.right (mix L z x) j,
      ?_,?_,fun j x => (W.hl _ _).mono (Nat.zero_le h),?_⟩
    · intro j x y hxy
      have e : mix L x z = mix L y z := by
        funext i
        by_cases hi : i ∈ L <;> simp [mix,hi,hxy]
      simp only [e]
    · intro j x y hxy
      have e : mix L z x = mix L z y := by
        funext i
        by_cases hi : i ∈ L
        · simp [mix,hi]
        · simp [mix,hi,hxy i (mem_compl.mpr hi)]
      simp only [e]
    · intro x
      have e : mix L (mix L x z) (mix L z x) = x := by
        funext i
        by_cases hi : i ∈ L <;> simp [mix,hi]
      exact (congrArg (power (target S t).entries n) e.symm).trans (W.entry _ _)
  · exact fun _ => ⟨0,0,High.zero _,Low.zero _,by simp⟩
  · rw [Fintype.card_fun,Fintype.card_fin,card,pow_mul]
    rfl

#print axioms target_attain
end ATG.Partition
