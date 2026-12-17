import GeoJointPayoff
import GeoDualPrice
import GeoExtension

/-! The signed price difference is the log mass of cut payoffs
multiplied by the total width. The demand and selector shift every
branch by the same amount. -/
namespace ATG.Geo
open Finset
open scoped Classical

theorem joint_margin_eq {B I : Type} [Fintype B] [Fintype I] [Nonempty I]
    (D : Finset (Finset (Fin 4))) {q : ↥D → ℝ} (hq : q ∈ stdSimplex ℝ (↥D))
    (P : Cuts (Fin 4)) (hp : 0 < width P.w univ)
    (w : ∀ s, width P.w s = width P.w univ * jointWidth D q s)
    (T : B → Finset (Fin 4)) (t : B → ℕ) (S : I → Finset (Fin 4)) (x : I → ℕ) (k : ℕ) :
    P.quoteSupply S x k - (∑ a, (t a : ℝ) * width P.w (T a)) =
      width P.w univ * jointMargin (cutPayoff D T t S x k) q := by
  have weighted (s : Finset (Fin 4)) (c : ℝ) :
      (∑ j : ↥D, q j * (if Cross j.val s then c else 0)) = c * jointWidth D q s := by
    rw [jointWidth,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split <;> ring
  have score (i : I) : jointScore (cutPayoff D T t S x k) q i =
      (k : ℝ) + (x i : ℝ) * jointWidth D q (S i) -
        ∑ a, (t a : ℝ) * jointWidth D q (T a) := by
    simp only [jointScore,cutPayoff,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
      ← sum_mul,hq.2,one_mul,weighted]
    simp only [mul_sum]
    rw [sum_comm]
    exact congrArg (_ - ·) (sum_congr rfl fun a _ => weighted (T a) (t a))
  have demand : (∑ a, (t a : ℝ) * width P.w (T a)) =
      (∑ a, (t a : ℝ) * jointWidth D q (T a)) * width P.w univ := by
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by rw [w (T a)]; ring
  rw [Cuts.quoteSupply,add_sub_assoc,sumPrice_add_eq hp,jointMargin]
  congr 3
  refine sum_congr rfl fun i _ => ?_
  congr 1
  dsimp only
  rw [div_eq_iff hp.ne',score,demand,w (S i)]
  ring

#print axioms joint_margin_eq
end ATG.Geo
