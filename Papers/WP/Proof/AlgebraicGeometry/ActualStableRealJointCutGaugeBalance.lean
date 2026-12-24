import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePair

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

def leakage (ε : ℝ) (j : ℕ) :=
  edgeIntegral hr K.height (regularPart hr K.N t a ε) (K.difference ε j) (K.changeForm ε j)

theorem leakage_limit (ε : ℝ) (j : ℕ) :
    Tendsto (K.leakage ε j) atTop
      (𝓝 (capVolume hr t 0 a -
        totalDensity hr (K.N.metrics.curvature 0 + K.correctionForm j))) := by
  have h : finiteDensity hr (K.N.metrics.curvature 0 + K.correctionForm j) := K.mass.1 j
  rw [← K.corrected_eq ε j] at h ⊢
  exact edge_limit hr K.N K.height K.bound t a ε _ _ (K.difference_pair ε j) h

theorem balance (ε : ℕ → ℝ) :
    Tendsto (fun j => limUnder atTop (K.leakage (ε j) j)) atTop
      (𝓝 (capVolume hr t 0 a - ((ν₁) {x | a ≤ pairMoment 0 t.succ x}).toReal)) := by
  have h : Tendsto (fun j => totalDensity hr (K.N.metrics.curvature 0 + K.correctionForm j))
      atTop (𝓝 ((ν₁) {x | a ≤ pairMoment 0 t.succ x}).toReal) := K.mass.2
  exact (tendsto_const_nhds.sub h).congr' (Eventually.of_forall fun j =>
    (K.leakage_limit (ε j) j).limUnder_eq.symm)

theorem cap_iff (ε : ℕ → ℝ) :
    ((ν₁) {x | a ≤ pairMoment 0 t.succ x}).toReal = capVolume hr t 0 a ↔
      Tendsto (fun j => limUnder atTop (K.leakage (ε j) j)) atTop (𝓝 0) := by
  constructor
  · intro h
    simpa only [h,sub_self] using K.balance ε
  exact fun h => (sub_eq_zero.mp (tendsto_nhds_unique (K.balance ε) h)).symm

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
