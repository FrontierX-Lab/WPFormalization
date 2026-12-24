import Mathlib.LinearAlgebra.BilinearForm.Hom
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPPolygonHolonomyTraceForm

/-! The actual ordered polygon trace is an alternating bilinear form of
the right logarithmic derivatives of the original marked letters. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open scoped MatrixGroups

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "S₂" => SL(2, ℝ)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private def polygonAdjointLinear (A : S₂) : M₂ →ₗ[ℝ] M₂ where
  toFun := actualMarkedSL2Adjoint A
  map_add' X Y := by simp only [actualMarkedSL2Adjoint, mul_add, add_mul]
  map_smul' c X := by
    change actualMarkedSL2Adjoint A (c • X) = c • actualMarkedSL2Adjoint A X
    simp only [actualMarkedSL2Adjoint, Matrix.mul_smul, Matrix.smul_mul]

private theorem polygonAdjointLinear_apply (A : S₂) (X : M₂) :
    polygonAdjointLinear A X = actualMarkedSL2Adjoint A X := rfl

private theorem polygonAdjointLinear_eq_of_signed {A B : S₂} (h : A = B ∨ A = -B) :
    polygonAdjointLinear A = polygonAdjointLinear B := by
  rcases h with rfl | rfl
  · rfl
  · have hInv : ((-B : S₂)⁻¹) = -(B⁻¹ : S₂) := by
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_neg, neg_mul_neg, ← Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel]
    apply LinearMap.ext
    intro X
    rw [polygonAdjointLinear_apply, polygonAdjointLinear_apply, actualMarkedSL2Adjoint,
      actualMarkedSL2Adjoint, hInv, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_neg, neg_mul, neg_mul_neg]

private def polygonWordRightLogLinear : List (S₂ × (V →ₗ[ℝ] M₂)) → V →ₗ[ℝ] M₂
  | [] => 0
  | a :: w => a.2 + (polygonAdjointLinear a.1).comp (polygonWordRightLogLinear w)

private theorem polygonWordRightLogLinear_apply (w : List (S₂ × (V →ₗ[ℝ] M₂))) (v : V) :
    polygonWordRightLogLinear w v = actualWPWordRightLog (w.map fun a => (a.1, a.2 v)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a.2 v + actualMarkedSL2Adjoint a.1 (polygonWordRightLogLinear w v) =
      a.2 v + actualMarkedSL2Adjoint a.1 (actualWPWordRightLog (w.map fun b => (b.1, b.2 v)))
    rw [ih]

private theorem polygonWordRightLogLinear_eq_of_signed_lifts
    {u v : List (S₂ × (V →ₗ[ℝ] M₂))}
    (h : List.Forall₂ (fun a b => (a.1 = b.1 ∨ a.1 = -b.1) ∧ a.2 = b.2) u v) :
    polygonWordRightLogLinear u = polygonWordRightLogLinear v := by
  induction h with
  | nil => rfl
  | @cons a b u v hEntry hTail ih =>
    simp only [polygonWordRightLogLinear, hEntry.2, polygonAdjointLinear_eq_of_signed hEntry.1, ih]

private def polygonTraceProduct : LinearMap.BilinForm ℝ M₂ :=
  LinearMap.mk₂ ℝ (fun X Y => (X * Y).trace)
    (fun X X' Y => by rw [add_mul, Matrix.trace_add])
    (fun c X Y => by rw [Matrix.smul_mul, Matrix.trace_smul])
    (fun X Y Y' => by rw [mul_add, Matrix.trace_add])
    (fun c X Y => by rw [Matrix.mul_smul, Matrix.trace_smul])

/-- The true polygon form on linear readouts of the original word's marked
letter derivatives. -/
def actualWPPolygonTraceBilinear : List (S₂ × (V →ₗ[ℝ] M₂)) → LinearMap.BilinForm ℝ V
  | [] => 0
  | a :: w =>
    let transported := (polygonAdjointLinear a.1).comp (polygonWordRightLogLinear w)
    let paired := polygonTraceProduct.comp a.2 transported
    actualWPPolygonTraceBilinear w + paired - paired.flip

theorem actualWPPolygonTraceBilinear_apply (w : List (S₂ × (V →ₗ[ℝ] M₂))) (u v : V) :
    actualWPPolygonTraceBilinear w u v =
      actualWPPolygonTraceForm (w.map fun a => (a.1, a.2 u, a.2 v)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [actualWPPolygonTraceBilinear, polygonTraceProduct, polygonAdjointLinear_apply, ih,
      polygonWordRightLogLinear_apply, actualWPPolygonTraceForm, List.map_map, Function.comp_def]

theorem actualWPPolygonTraceBilinear_swap (w : List (S₂ × (V →ₗ[ℝ] M₂))) (u v : V) :
    actualWPPolygonTraceBilinear w u v = -actualWPPolygonTraceBilinear w v u := by
  induction w with
  | nil => simp [actualWPPolygonTraceBilinear]
  | cons a w ih =>
    simp only [actualWPPolygonTraceBilinear, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.BilinForm.flip_apply, ih]
    ring

/-- Changing the central sign of any determinant-one letter lift preserves
the original bilinear form on the same right logarithmic directions. -/
theorem actualWPPolygonTraceBilinear_eq_of_signed_lifts
    {u v : List (S₂ × (V →ₗ[ℝ] M₂))}
    (h : List.Forall₂ (fun a b => (a.1 = b.1 ∨ a.1 = -b.1) ∧ a.2 = b.2) u v) :
    actualWPPolygonTraceBilinear u = actualWPPolygonTraceBilinear v := by
  induction h with
  | nil => rfl
  | @cons a b u v hEntry hTail ih =>
    simp only [actualWPPolygonTraceBilinear, hEntry.2, polygonAdjointLinear_eq_of_signed hEntry.1,
      polygonWordRightLogLinear_eq_of_signed_lifts hTail, ih]

end WP.V5.GenuineChildCut
