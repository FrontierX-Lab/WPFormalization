import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMixedLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeResidue

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff

open Physical.SmoothCurves Physical.Boundary

def BoundedChart (N : Scalar hr₁ 0) (H : Height hr₁) :=
  ∀ b, UniformPerturbations N H ((fullCover hr).normalized R₁ b)

theorem local_continuous (t : Fin n) (a ε : ℝ) (η : (Y₀).forms 1)
    (b : Fin (finite hr).choose) :
    ContinuousOn (localShift hr t a ε η ((V₀).piece b).target)
      ((fullCover hr).normalized R₁ b).realSupport := by
  let i := ((V₀).piece b).target
  have hs : ((fullCover hr).normalized R₁ b).realSupport ⊆ (Y₀).chart i :=
    fun _ hx => ((V₀).piece b).inside hx
  exact (((((localized hr t ε).curvature.property.1 i).continuousOn.const_smul a).neg).add
    (((Y₀).differential 1 η).property.1 i).continuousOn).mono hs

theorem cap_physical (N : Scalar hr₁ 0) (H : Height hr₁) (h : BoundedChart hr N H)
    (t : Fin n) (a ε : ℝ) (η : (Y₀).forms 1) :
    capVolume hr t 0 a =
      ∑ b, ∫ x, ((V₀).normalized S₀ b).realWeight x *
        liouville (N.metrics.curvature 0 ((V₀).piece b).target x +
          localShift hr t a ε η ((V₀).piece b).target x) := by
  have hl := tendsto_finsetSum Finset.univ fun b _ =>
    (mixed_limit N H _ (h b) _ (local_continuous hr t a ε η b)).2
  simp_rw [full_weight] at hl
  refine tendsto_nhds_unique ?_ hl
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
  rw [cap_regular hr t a ε η ((N.metrics.gauge 0 H).truncate j)]
  simp_rw [full_weight]
  rfl

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
