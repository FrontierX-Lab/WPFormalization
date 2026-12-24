import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! Absolute marked trace grows with the original width. On a cyclically
reduced word, the signed column coordinates express the trace through matrices
whose entries are nonnegative and nondecreasing for widths at least two. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact.MarkedTrace

open FreeGroup

abbrev Letter := Bool × Bool
abbrev RealMatrix := Matrix (Fin 2) (Fin 2) ℝ

private def letterSign (b : Bool) : ℝ := if b then 1 else -1

def matrixLetter (w : ℝ) (p : Letter) : RealMatrix :=
  let a := if p.2 then w else -w
  if p.1 then !![1,a; 0,1] else !![1,0; -a,1]

def matrixWord (w : ℝ) (L : List Letter) : RealMatrix :=
  (L.map (matrixLetter w)).prod

private theorem matrixWord_cons (w : ℝ) (p : Letter) (l : List Letter) :
    matrixWord w (p :: l) = matrixLetter w p * matrixWord w l := rfl

private def orientation (p : Letter) : ℝ := if p.1 then letterSign p.2 else -letterSign p.2

private theorem orientation_cases (p : Letter) : orientation p = 1 ∨ orientation p = -1 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [orientation,letterSign]

private def coordinate (p : Letter) : RealMatrix :=
  if p.1 then !![orientation p,-1; 0,1] else !![-1,orientation p; 1,0]

private def coordinateInv (p : Letter) : RealMatrix :=
  if p.1 then !![orientation p,orientation p; 0,1] else !![0,1; orientation p,orientation p]

set_option maxHeartbeats 500000 in
private theorem coordinate_inverses (p : Letter) :
    coordinate p * coordinateInv p = 1 ∧ coordinateInv p * coordinate p = 1 := by
  rcases p with ⟨a,b⟩
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    norm_num [coordinate,coordinateInv,orientation,letterSign,Matrix.mul_apply,Fin.sum_univ_two]

private def transitionSign (p q : Letter) : ℝ :=
  if p.1 = q.1 then 1 else orientation q

private def transition (w : ℝ) (p q : Letter) : RealMatrix :=
  if p.1 = q.1 then !![1,w; 0,1]
  else !![w - 1,w - 1 + orientation q * orientation p; 1,1]

set_option maxHeartbeats 1000000 in
private theorem transition_eq (w : ℝ) (p q : Letter) (h : p.1 = q.1 → p.2 = q.2) :
    transition w p q = transitionSign p q •
      (coordinate p * matrixLetter w p * coordinateInv q) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [transition,transitionSign,coordinate,coordinateInv,orientation,letterSign,
        matrixLetter,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem transition_nonneg (w : ℝ) (hw : 2 ≤ w) (p q : Letter) (i j : Fin 2) :
    0 ≤ transition w p q i j := by
  by_cases h : p.1 = q.1
  · fin_cases i <;> fin_cases j <;> norm_num [transition,h] <;> linarith only [hw]
  · rcases orientation_cases p with hP | hP <;> rcases orientation_cases q with hQ | hQ <;>
      fin_cases i <;> fin_cases j <;> norm_num [transition,h,hP,hQ] <;> linarith only [hw]

private theorem transition_monotone (u w : ℝ) (huw : u ≤ w) (p q : Letter) (i j : Fin 2) :
    transition u p q i j ≤ transition w p q i j := by
  by_cases h : p.1 = q.1 <;> fin_cases i <;> fin_cases j <;>
    norm_num [transition,h] <;> linarith only [huw]

private def transitionProduct (w : ℝ) (q : Letter) : List Letter → RealMatrix
  | [] => 1
  | p :: l => transition w p (l.headD q) * transitionProduct w q l

private def signProduct (q : Letter) : List Letter → ℝ
  | [] => 1
  | p :: l => transitionSign p (l.headD q) * signProduct q l

private theorem signProduct_cases (q : Letter) (l : List Letter) :
    signProduct q l = 1 ∨ signProduct q l = -1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons p l ih =>
    unfold signProduct transitionSign
    split
    · simpa only [one_mul] using ih
    · rcases orientation_cases (l.headD q) with h | h <;>
        rcases ih with h' | h' <;> rw [h,h'] <;> norm_num

private theorem transitionProduct_eq (w : ℝ) (q : Letter) (L : List Letter)
    (hL : IsReduced (L ++ [q])) :
    transitionProduct w q L =
      signProduct q L • (coordinate (L.headD q) * matrixWord w L * coordinateInv q) := by
  induction L with
  | nil =>
    simpa only [transitionProduct,signProduct,List.headD_nil,matrixWord,List.map_nil,
      List.prod_nil,mul_one,one_smul] using
      (coordinate_inverses q).1.symm
  | cons p l ih =>
    have hAdj : p.1 = (l.headD q).1 → p.2 = (l.headD q).2 := by
      cases l with
      | nil => exact (isReduced_cons_cons.mp hL).1
      | cons r l => exact (isReduced_cons_cons.mp hL).1
    have hTail : IsReduced (l ++ [q]) := List.IsChain.tail hL
    rw [transitionProduct,transition_eq w p _ hAdj,ih hTail,signProduct,matrixWord_cons,List.headD_cons]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (signProduct q l) (transitionSign p (l.headD q))]
    congr 1
    calc
      _ = ((coordinate p * matrixLetter w p) *
          (coordinateInv (l.headD q) * coordinate (l.headD q))) *
          matrixWord w l * coordinateInv q := by simp only [mul_assoc]
      _ = _ := by simp only [(coordinate_inverses (l.headD q)).2,mul_one,mul_assoc]

private theorem transitionProduct_nonneg (w : ℝ) (hw : 2 ≤ w)
    (q : Letter) (L : List Letter) (i j : Fin 2) : 0 ≤ transitionProduct w q L i j := by
  induction L generalizing i j with
  | nil => fin_cases i <;> fin_cases j <;> norm_num [transitionProduct]
  | cons p l ih =>
    rw [transitionProduct,Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (transition_nonneg w hw p (l.headD q) i k) (ih k j)

private theorem transitionProduct_monotone (u w : ℝ) (hu : 2 ≤ u) (huw : u ≤ w)
    (q : Letter) (L : List Letter) (i j : Fin 2) :
    transitionProduct u q L i j ≤ transitionProduct w q L i j := by
  induction L generalizing i j with
  | nil => exact le_rfl
  | cons p l ih =>
    simp only [transitionProduct,Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul (transition_monotone u w huw p (l.headD q) i k)
        (ih k j) (transitionProduct_nonneg u hu q l k j)
        (transition_nonneg w (hu.trans huw) p (l.headD q) i k)

private theorem trace_transitionProduct (w : ℝ) (hw : 2 ≤ w)
    (p : Letter) (l : List Letter) (h : IsCyclicallyReduced (p :: l)) :
    Matrix.trace (transitionProduct w p (p :: l)) =
      |Matrix.trace (matrixWord w (p :: l))| := by
  have hEnd : IsReduced ((p :: l) ++ [p]) :=
    List.IsChain.append h.1 IsReduced.singleton fun a ha b hb =>
      h.2 a ha b (by simpa only [List.head?_cons] using hb)
  have hEq := congrArg Matrix.trace (transitionProduct_eq w p (p :: l) hEnd)
  rw [List.headD_cons,Matrix.trace_smul,Matrix.trace_mul_cycle,(coordinate_inverses p).2,
    one_mul,smul_eq_mul] at hEq
  have hNonneg : 0 ≤ Matrix.trace (transitionProduct w p (p :: l)) :=
    Finset.sum_nonneg fun i _ => transitionProduct_nonneg w hw p (p :: l) i i
  calc
    Matrix.trace (transitionProduct w p (p :: l)) =
      |Matrix.trace (transitionProduct w p (p :: l))| := (abs_of_nonneg hNonneg).symm
    _ = _ := by
      rw [hEq,abs_mul]
      rcases signProduct_cases p (p :: l) with hSign | hSign <;>
        simp only [hSign,abs_neg,abs_one,one_mul]

theorem matrixWord_abs_trace_monotone (u w : ℝ) (hu : 2 ≤ u) (huw : u ≤ w)
    (L : List Letter) (hL : IsCyclicallyReduced L) :
    |Matrix.trace (matrixWord u L)| ≤ |Matrix.trace (matrixWord w L)| := by
  cases L with
  | nil => exact le_rfl
  | cons p l =>
    rw [← trace_transitionProduct u hu p l hL,← trace_transitionProduct w (hu.trans huw) p l hL]
    exact Finset.sum_le_sum fun i _ => transitionProduct_monotone u w hu huw p (p :: l) i i

end WP.V5.Spectral.SchulzeExact.MarkedTrace
