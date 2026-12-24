import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPTwistContractionVolumeDensity

/-! The sign of an oriented twist direction preserves the original volume density. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "M" => Matrix I I ℝ
local notation "M₂" => Matrix (I ⊕ I) (I ⊕ I) ℝ

/-- Independent sign choices for actual twists leave the determinant one. -/
theorem actualWPSignedTwistContractionVolumeDet (A : M) (s : I → ℝ)
    (hs : ∀ i, s i * s i = 1) :
    (fromBlocks A (diagonal s) (-diagonal s) 0 : M₂).det = 1 := by
  let D : M := diagonal s
  let C : M₂ := fromBlocks 1 0 0 D
  let R : M₂ := fromBlocks A 1 (-1) 0
  have hD : D * D = 1 := by
    change diagonal s * diagonal s = 1
    rw [diagonal_mul_diagonal, show (fun i => s i * s i) = fun _ => 1 from funext hs,
      diagonal_one]
  have hC : C * C = 1 := by
    simp only [C, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, hD, fromBlocks_one]
  have hR : R.det = 1 := actualWPTwistContractionVolumeDet A
  have hChange : C * R * C = (fromBlocks A D (-D) 0 : M₂) := by
    simp only [C, R, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, mul_neg, neg_zero]
  change (fromBlocks A D (-D) 0 : M₂).det = 1
  rw [← hChange, det_mul, det_mul, hR, mul_one, ← det_mul, hC, det_one]

/-- The positive density in the original length and twist coordinates is unchanged. -/
theorem actualWPSignedTwistContractionVolumeDensity (A : M) (s : I → ℝ)
    (hs : ∀ i, s i * s i = 1) :
    Real.sqrt (fromBlocks A (diagonal s) (-diagonal s) 0 : M₂).det = 1 := by
  rw [actualWPSignedTwistContractionVolumeDet A s hs, Real.sqrt_one]

end WP.V5.GenuineChildCut
