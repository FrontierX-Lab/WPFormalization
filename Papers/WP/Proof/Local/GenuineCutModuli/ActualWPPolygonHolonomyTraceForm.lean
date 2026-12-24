import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPMarkedSL2TraceAdjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! On the original ordered holonomy word the polygon fan pairs two
variations using the real trace. Contraction by true conjugation telescopes
to the right and left boundary Maurer–Cartan terms. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Matrix
open scoped MatrixGroups

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "S₂" => SL(2, ℝ)

private theorem wordAdjoint_sub (g : S₂) (X Y : M₂) :
    actualMarkedSL2Adjoint g (X - Y) =
      actualMarkedSL2Adjoint g X - actualMarkedSL2Adjoint g Y := by
  simp only [actualMarkedSL2Adjoint, mul_sub, sub_mul]

private theorem wordAdjoint_add (g : S₂) (X Y : M₂) :
    actualMarkedSL2Adjoint g (X + Y) =
      actualMarkedSL2Adjoint g X + actualMarkedSL2Adjoint g Y := by
  simp only [actualMarkedSL2Adjoint, mul_add, add_mul]

private theorem wordAdjoint_trace_pairing (g : S₂) (X Y : M₂) :
    (actualMarkedSL2Adjoint g X * actualMarkedSL2Adjoint g Y).trace = (X * Y).trace := by
  rw [actualMarkedSL2Adjoint_trace_mul, ← actualMarkedSL2Adjoint_mul, inv_mul_cancel,
    actualMarkedSL2Adjoint_one]

/-- The right logarithmic variation of the actual ordered product,
computed by the same original adjoint transport. -/
def actualWPWordRightLog : List (S₂ × M₂) → M₂
  | [] => 0
  | a :: w => a.2 + actualMarkedSL2Adjoint a.1 (actualWPWordRightLog w)

/-- The signed fan of the actual polygon evaluated on two right-log
variations. Each ordered letter uses the exact real trace. -/
def actualWPPolygonTraceForm : List (S₂ × M₂ × M₂) → ℝ
  | [] => 0
  | a :: w =>
    let X := actualWPWordRightLog (w.map (fun i => (i.1, i.2.1)))
    let Y := actualWPWordRightLog (w.map (fun i => (i.1, i.2.2)))
    actualWPPolygonTraceForm w + (a.2.1 * actualMarkedSL2Adjoint a.1 Y).trace -
      (a.2.2 * actualMarkedSL2Adjoint a.1 X).trace

/-- The conjugation tangent of each actual marked letter has right log
`Z − Ad_g Z`. Its ordered total is the true conjugation tangent of the word. -/
theorem actualWPWordRightLog_conjugation (Z : M₂) (w : List S₂) :
    actualWPWordRightLog (w.map (fun g => (g, Z - actualMarkedSL2Adjoint g Z))) =
      Z - actualMarkedSL2Adjoint w.prod Z := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil, actualWPWordRightLog,
      actualMarkedSL2Adjoint_one, sub_self]
  | cons g w ih =>
    simp only [List.map_cons, List.prod_cons, actualWPWordRightLog, ih, wordAdjoint_sub,
      actualMarkedSL2Adjoint_mul]
    abel

/-- The exact boundary expression and the letter contributions before
paired sides cancel. This is a finite trace identity on the real word. -/
theorem actualWPPolygonTraceForm_conjugation (Z : M₂) (w : List (S₂ × M₂)) :
    actualWPPolygonTraceForm (w.map (fun i => (i.1, Z - actualMarkedSL2Adjoint i.1 Z, i.2))) =
      ((Z + actualMarkedSL2Adjoint (w.map Prod.fst).prod Z) * actualWPWordRightLog w).trace -
        (w.map (fun i => ((Z + actualMarkedSL2Adjoint i.1 Z) * i.2).trace)).sum := by
  induction w with
  | nil => simp [actualWPPolygonTraceForm, actualWPWordRightLog]
  | cons a w ih =>
    let g := a.1
    let y := a.2
    let W := (w.map Prod.fst).prod
    let V := actualWPWordRightLog w
    let defect := (w.map (fun i => ((Z + actualMarkedSL2Adjoint i.1 Z) * i.2).trace)).sum
    have hX : actualWPWordRightLog
        ((w.map (fun i => (i.1, Z - actualMarkedSL2Adjoint i.1 Z, i.2))).map
          (fun i => (i.1, i.2.1))) = Z - actualMarkedSL2Adjoint W Z := by
      have h := actualWPWordRightLog_conjugation Z (w.map Prod.fst)
      simpa only [List.map_map, Function.comp_def, W] using h
    have hY : actualWPWordRightLog
        ((w.map (fun i => (i.1, Z - actualMarkedSL2Adjoint i.1 Z, i.2))).map
          (fun i => (i.1, i.2.2))) = V := by
      rw [List.map_map]
      change actualWPWordRightLog (w.map fun i => (i.1, i.2)) = V
      have h : (fun i : S₂ × M₂ => (i.1, i.2)) = id := funext Prod.eta
      rw [h, List.map_id]
    simp only [List.map_cons, List.prod_cons, actualWPPolygonTraceForm, actualWPWordRightLog,
      List.sum_cons, hX, hY, ih]
    change ((Z + actualMarkedSL2Adjoint W Z) * V).trace - defect +
      ((Z - actualMarkedSL2Adjoint g Z) * actualMarkedSL2Adjoint g V).trace -
      (y * actualMarkedSL2Adjoint g (Z - actualMarkedSL2Adjoint W Z)).trace =
        ((Z + actualMarkedSL2Adjoint (g * W) Z) *
          (y + actualMarkedSL2Adjoint g V)).trace -
        (((Z + actualMarkedSL2Adjoint g Z) * y).trace + defect)
    rw [← wordAdjoint_trace_pairing g (Z + actualMarkedSL2Adjoint W Z) V]
    rw [wordAdjoint_add, wordAdjoint_sub, actualMarkedSL2Adjoint_mul]
    rw [Matrix.trace_mul_comm y
      (actualMarkedSL2Adjoint g Z - actualMarkedSL2Adjoint g (actualMarkedSL2Adjoint W Z))]
    simp only [add_mul, mul_add, sub_mul, Matrix.trace_add, Matrix.trace_sub]
    ring

/-- The contribution of the inverse occurrence cancels the forward one
with the true inverse right logarithmic differential. -/
theorem actualWPPolygonTraceForm_inverseLetter_cancels (Z Y : M₂) (g : S₂) :
    ((Z + actualMarkedSL2Adjoint g Z) * Y).trace +
      ((Z + actualMarkedSL2Adjoint g⁻¹ Z) * (-actualMarkedSL2Adjoint g⁻¹ Y)).trace = 0 := by
  rw [mul_neg, Matrix.trace_neg, ← sub_eq_add_neg, sub_eq_zero]
  rw [Matrix.trace_mul_comm (Z + actualMarkedSL2Adjoint g⁻¹ Z), actualMarkedSL2Adjoint_trace_mul,
    inv_inv, wordAdjoint_add, ← actualMarkedSL2Adjoint_mul, mul_inv_cancel,
    actualMarkedSL2Adjoint_one, add_comm (actualMarkedSL2Adjoint g Z) Z,
    Matrix.trace_mul_comm Y (Z + actualMarkedSL2Adjoint g Z)]

end WP.V5.GenuineChildCut
