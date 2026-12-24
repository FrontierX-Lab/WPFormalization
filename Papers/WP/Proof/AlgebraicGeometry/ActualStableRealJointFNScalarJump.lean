import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNWeightedChern

/-! Real weighted transition functions for positive Hermitian norms of the actual lines. -/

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

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving ContinuousAlternatingMap
namespace SmoothCurves
local notation "R" => comparisons hr

local notation "C" => complexAtlas hr
local notation "Arr" => Arrow (comparisons hr)

def normJump (M : OpenComplexLineFrames (diagram (comparisons hr)))
    (a : Arr) (z : Model d₀) : ℝ :=
  Real.log (Complex.normSq (M.changeFrame a z))

def jump (L : Fin n → ℝ) (a : Arr) (z : Model d₀) : ℝ :=
  2 * Real.pi ^ 2 * normJump hr (detLine R (frames hr)) a z +
    ∑ k, L k ^ 2 / 2 * normJump hr (cotangent hr k) a z

theorem log_transform (M : OpenComplexLineFrames (diagram (comparisons hr)))
    (u : Hermitian.Metric (SmoothCurves.line hr M)) (a : Arr) (z : Model d₀)
    (h : z ∈ (C).overlap a) :
    logWeight hr M u ((C).source a) ((complexify d₀).symm z) =
    logWeight hr M u ((C).target a) ((complexify d₀).symm ((C).arrow a z)) +
      normJump hr M a z := by
  simp only [logWeight,ContinuousLinearEquiv.apply_symm_apply]
  rw [u.compatible a z h,Real.log_mul,add_comm]
  · rfl
  · exact (Complex.normSq_pos.mpr ((SmoothCurves.line hr M).nonzero _ _ h)).ne'
  · exact (u.positive _ _ ((C).mapsTo a h)).ne'

theorem Metrics.transform (N : Metrics hr) (L : Fin n → ℝ) (a : Arr) (z : Model d₀)
    (h : z ∈ (C).overlap a) :
    N.weight L ((C).source a) ((complexify d₀).symm z) =
    N.weight L ((C).target a) ((complexify d₀).symm ((C).arrow a z)) + jump hr L a z := by
  simp only [Metrics.weight,log_transform hr _ N.logarithmic a z h,
    log_transform hr _ (N.marked _) a z h,jump,mul_add,Finset.sum_add_distrib]
  abel

structure Scalar (L : Fin n → ℝ) where
  value : Idx → V → ℝ
  smooth : ∀ i x, x ∈ smoothOpen hr i → ContDiffAt ℝ ∞ (value i) x
  transform : ∀ (a : Arr) (z : Model d₀), z ∈ (C).overlap a →
    value ((C).source a) ((complexify d₀).symm z) =
    value ((C).target a) ((complexify d₀).symm ((C).arrow a z)) + jump hr L a z

def Metrics.scalar (N : Metrics hr) (L : Fin n → ℝ) : Scalar hr L where
  value := N.weight L
  smooth i _ := N.smooth_weight L i
  transform := N.transform hr L

end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
