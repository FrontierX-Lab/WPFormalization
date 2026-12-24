import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedPolynomial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointTransport

/-! Read a fixed second curvature coefficient before and after coordinate change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

open Surface.Degree

theorem volume_pullback {d : ℕ} (Q E : Alt d 2) (A : RealModel d →L[ℝ] RealModel d)
    (p : ℕ) :
    orderVolume (Q.compContinuousLinearMap A) (E.compContinuousLinearMap A) p =
      A.det * orderVolume Q E p := by
  rw [← fixed_weight_volume,← fixed_weight_volume,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Q.compContinuousLinearMap A + node i • E.compContinuousLinearMap A =
      (Q + node i • E).compContinuousLinearMap A := rfl
  rw [he,liouville_pullback,mul_left_comm]

theorem volume_continuous {d : ℕ} (p : ℕ) :
    Continuous (fun z : Alt d 2 × Alt d 2 => orderVolume z.1 z.2 p) := by
  simp_rw [← fixed_weight_volume]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    ((liouville_continuous d).comp (continuous_fst.add (continuous_snd.const_smul (node i))))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
