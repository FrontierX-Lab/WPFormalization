import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShieldSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePrimitive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakShield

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
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x

def shieldSize (k : ℕ) := (1 / 16 : ℝ) / ((k : ℝ) + 1)

theorem shieldSize_bounds (k : ℕ) : 0 < shieldSize k ∧ shieldSize k ≤ 1 / 16 := by
  unfold shieldSize
  exact ⟨by positivity,div_le_self (by norm_num) (by simp)⟩

theorem shieldSize_limit : Tendsto shieldSize atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

def barrier (k : ℕ) := K.shield (shieldSize k)

theorem dense_barrier (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (j : ℕ) :
    DenseShield (Y₀) (interior hr) K.strip (K.N.metrics.curvature 0) (K.correctionForm j)
      K.bending (K.primitive j) K.connection K.moment K.barrier :=
  ⟨fun k i _ => K.shield_regular (shieldSize_bounds k).1 (le_trans (shieldSize_bounds k).2
      (by norm_num)) i,
    fun i x _ => K.shield_limit shieldSize_limit (fun k => (shieldSize_bounds k).1) i x,
    fun k => K.shield_change (shieldSize k),
    fun k => K.shield_support hK (shieldSize_bounds k).1 (shieldSize_bounds k).2,
    fun k i _ => K.shield_flux_dense hT j (shieldSize_bounds k).1 (shieldSize_bounds k).2 i,
    fun k i _ => K.strip_frequent hT j (shieldSize_bounds k).1 (shieldSize_bounds k).2 i⟩

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
