import Mathlib.Algebra.DualNumber
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPMarkedHandlePrefixMap

/-! The actual real reduction and constant inclusion of determinant-one
dual holonomies preserve the true original ordered relation. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open scoped MatrixGroups

local notation "S₂" => SL(2, ℝ)
local notation "D₂" => SL(2, DualNumber ℝ)

/-- Reduction of actual determinant-one dual matrices to their real holonomy. -/
def actualMarkedSL2DualPrimal : D₂ →* S₂ :=
  Matrix.SpecialLinearGroup.map (TrivSqZeroExt.fstHom ℝ ℝ ℝ).toRingHom

/-- A constant real holonomy represented as an actual determinant-one dual matrix. -/
def actualMarkedSL2DualConstant : S₂ →* D₂ :=
  Matrix.SpecialLinearGroup.map (TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ).toRingHom

theorem actualMarkedSL2DualConstant_primal (A : S₂) :
    actualMarkedSL2DualPrimal (actualMarkedSL2DualConstant A) = A := by
  apply Subtype.ext
  funext i j
  rfl

theorem actualMarkedSL2DualPrimal_handleWord (P Q : D₂) :
    actualMarkedSL2DualPrimal (actualMarkedHandleWord P Q) =
      actualMarkedHandleWord (actualMarkedSL2DualPrimal P) (actualMarkedSL2DualPrimal Q) :=
  actualMarkedHandleWord_map actualMarkedSL2DualPrimal P Q

/-- Reduction reads the same original marked prefix, with every position retained. -/
theorem actualMarkedSL2DualPrimal_handlePrefix
    {n : ℕ} (P Q : Fin n → D₂) (i : Fin (n + 1)) :
    actualMarkedSL2DualPrimal (actualMarkedHandlePrefix P Q i) =
      actualMarkedHandlePrefix
        (actualMarkedSL2DualPrimal ∘ P) (actualMarkedSL2DualPrimal ∘ Q) i :=
  actualMarkedHandlePrefix_map actualMarkedSL2DualPrimal P Q i

theorem actualMarkedSL2DualConstant_handlePrefix
    {n : ℕ} (A B : Fin n → S₂) (i : Fin (n + 1)) :
    actualMarkedSL2DualConstant (actualMarkedHandlePrefix A B i) =
      actualMarkedHandlePrefix
        (actualMarkedSL2DualConstant ∘ A) (actualMarkedSL2DualConstant ∘ B) i :=
  actualMarkedHandlePrefix_map actualMarkedSL2DualConstant A B i

end WP.V5.GenuineChildCut
