import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPSignedTwistContractionVolumeDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLiouville

/-! The signed twist contraction block factors through a determinant-unit real shear. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

def signedBlock (A : Matrix I I ℝ) (s : I → ℝ) :=
  fromBlocks A (diagonal s) (-diagonal s) (0 : Matrix I I ℝ)

def darbouxMatrix (I : Type) [Fintype I] [DecidableEq I] :=
  fromBlocks (0 : Matrix I I ℝ) 1 (-1) (0 : Matrix I I ℝ)

def shear (A : Matrix I I ℝ) (s : I → ℝ) :=
  fromBlocks (1 : Matrix I I ℝ) (0 : Matrix I I ℝ) ((2 : ℝ)⁻¹ • A) (diagonal s)

theorem shear_product (A : Matrix I I ℝ) (h : Aᵀ = -A) (s : I → ℝ) :
    (shear A s)ᵀ * darbouxMatrix I * shear A s = signedBlock A s := by
  have e : (2 : ℝ)⁻¹ • A + (2 : ℝ)⁻¹ • A = A := by
    rw [← add_smul, show (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 by norm_num,one_smul]
  unfold shear darbouxMatrix signedBlock
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [h,e]

theorem shear_det (A : Matrix I I ℝ) (h : Aᵀ = -A) (s : I → ℝ)
    (hs : ∀ i, s i * s i = 1) : |(shear A s).det| = 1 := by
  have hd : (signedBlock A s).det = 1 := actualWPSignedTwistContractionVolumeDet A s hs
  have he : (darbouxMatrix I).det = 1 := actualWPTwistContractionVolumeDet 0
  rw [← shear_product A h s,det_mul,det_mul,det_transpose,he,mul_one] at hd
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,pow_two,hd,one_pow]

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
