import FluxCapacity
import Mathlib.Data.Matrix.Rank

/-! Extracting a large signed identity from two bijective chamber readings. -/
noncomputable section
namespace ATG.Boundary
open Finset

private theorem large_fiber {A C : Type} [Fintype A] [Fintype C] [Nonempty A]
    (f : A → C) : ∃ y : C, Nonempty {i // f i = y} ∧
      Fintype.card A ≤ Nat.card {i // f i = y} * Fintype.card C := by
  classical
  let F := fun y => Fintype.card {i // f i = y}
  letI : Nonempty C := Nonempty.map f inferInstance
  obtain ⟨y,_,maximal⟩ := univ.exists_max_image F univ_nonempty
  have sum : Fintype.card A = ∑ z, F z := by
    simpa [F] using (Fintype.sum_fiberwise f (fun _ => (1:ℕ))).symm
  have bound : Fintype.card A ≤ F y * Fintype.card C := by
    rw [sum]
    simpa only [sum_const,card_univ,smul_eq_mul,mul_comm] using
      (sum_le_sum (s := univ) (f := F) (g := fun _ => F y) maximal)
  refine ⟨y,?_,by simpa [F,Nat.card_eq_fintype_card] using bound⟩
  exact Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le bound))

/-- Fix b in the first reading, then one c of largest fiber in the second.
Any nonzero mixed position would be identified with its row word by
the first reading and with its column word by the second reading. -/
theorem signed_fiber {X Y A B C D : Type} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B]
    (M : Matrix X Y ℤ) (a : X → A) (b : Y → B) (c : X → C) (d : Y → D)
    (ab : Function.Bijective (fun p : {p : X × Y // M p.1 p.2 ≠ 0} => (a p.val.1,b p.val.2)))
    (cd : Function.Bijective (fun p : {p : X × Y // M p.1 p.2 ≠ 0} => (c p.val.1,d p.val.2)))
    (unit : ∀ x y, M x y ≠ 0 → M x y = 1 ∨ M x y = -1) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Fintype.card A * Fintype.card B ∧
      Fintype.card A ≤ r * Fintype.card C ∧
      ∃ (rows : Fin r → X) (cols : Fin r → Y) (sign : Fin r → ℤ),
        (∀ i, sign i = 1 ∨ sign i = -1) ∧
        ∀ i j, sign i * M (rows i) (cols j) = if i=j then 1 else 0 := by
  classical
  let e := Equiv.ofBijective _ ab
  let b₀ := Classical.arbitrary B
  let word := fun i => e.symm (i,b₀)
  let f := fun i => c (word i).val.1
  obtain ⟨z,ne,bound⟩ := large_fiber f
  let F := {i // f i = z}
  let r := Fintype.card F
  let index : Fin r → F := (Fintype.equivFin F).symm
  let pick := fun i => word (index i).val
  have hp : 0 < r := Fintype.card_pos_iff.mpr ne
  have hr : r ≤ Fintype.card A * Fintype.card B :=
    (Fintype.card_le_of_injective (fun i : F => i.val) Subtype.val_injective).trans
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  rw [Nat.card_eq_fintype_card] at bound
  let x := fun i => (pick i).val.1
  let y := fun i => (pick i).val.2
  have signs (i) : M (x i) (y i) = 1 ∨ M (x i) (y i) = -1 := unit _ _ (pick i).property
  refine ⟨r,hp,hr,bound,x,y,fun i => M (x i) (y i),signs,?_⟩
  intro i j
  split
  · subst j
    rcases signs i with h | h <;> simp [h]
  · rename_i hij
    have off : M (x i) (y j) = 0 := by
      by_contra nz
      let p : {p : X × Y // M p.1 p.2 ≠ 0} := ⟨(x i,y j),nz⟩
      have hb (k) : b (y k) = b₀ := congrArg Prod.snd (e.apply_symm_apply ((index k).val,b₀))
      have hc (k) : c (x k) = z := (index k).property
      have row : p = pick i := ab.1 (Prod.ext rfl ((hb j).trans (hb i).symm))
      have col : p = pick j := cd.1 (Prod.ext ((hc i).trans (hc j).symm) rfl)
      exact hij ((Fintype.equivFin F).symm.injective
        (Subtype.ext (congrArg Prod.fst (e.symm.injective (row.symm.trans col)))))
    rw [off,mul_zero]

#print axioms signed_fiber
end ATG.Boundary
