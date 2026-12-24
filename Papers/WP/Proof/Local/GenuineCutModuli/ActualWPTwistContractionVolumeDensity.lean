import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block

/-! The original Fenchel–Nielsen volume density is determined by the
twist-length contractions. The length-length entries may be arbitrary. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "M" => Matrix I I ℝ
local notation "M₂" => Matrix (I ⊕ I) (I ⊕ I) ℝ

private theorem actualWPTwistPairingRotation_det :
    (fromBlocks (0 : M) 1 (-1) 0 : M₂).det = 1 := by
  let U : M₂ := fromBlocks 1 1 0 1
  let V : M₂ := fromBlocks 1 0 (-1) 1
  have hU : U.det = 1 := by
    simp only [U, det_fromBlocks_zero₂₁, det_one, mul_one]
  have hV : V.det = 1 := by
    simp only [V, det_fromBlocks_zero₁₂, det_one, mul_one]
  have h : U * V * U = (fromBlocks (0 : M) 1 (-1) 0 : M₂) := by
    simp only [U, V, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, add_zero, zero_add, add_neg_cancel, neg_add_cancel]
  rw [← h, det_mul, det_mul, hU, hV, mul_one, mul_one]

/-- The volume determinant in the original length and twist order is
one if each twist contracts to its own length differential. -/
theorem actualWPTwistContractionVolumeDet (A : M) :
    (fromBlocks A 1 (-1) 0 : M₂).det = 1 := by
  let U : M₂ := fromBlocks 1 (-A) 0 1
  let R : M₂ := fromBlocks 0 1 (-1) 0
  have hU : U.det = 1 := by
    simp only [U, det_fromBlocks_zero₂₁, det_one, mul_one]
  have hR : R.det = 1 := actualWPTwistPairingRotation_det
  have h : U * R = (fromBlocks A 1 (-1) 0 : M₂) := by
    simp only [U, R, fromBlocks_multiply, Matrix.mul_one,
      Matrix.mul_zero, add_zero, zero_add, mul_neg, neg_neg]
  rw [← h, det_mul, hU, hR, mul_one]

/-- The resulting density with respect to the original coordinate
Lebesgue measure has the physical normalization of one. -/
theorem actualWPTwistContractionVolumeDensity (A : M) :
    Real.sqrt (fromBlocks A 1 (-1) 0 : M₂).det = 1 := by
  rw [actualWPTwistContractionVolumeDet, Real.sqrt_one]

end WP.V5.GenuineChildCut
