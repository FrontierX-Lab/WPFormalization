import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStrip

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

open Weak

theorem strip_fields :
    CompatibleOn (Y₀) K.strip K.connection ∧ CompatibleOn (Y₀) K.strip K.bending := by
  suffices h : ∀ e : Arrow S₀, ∀ x ∈ (Y₀).overlap e, x ∈ K.strip e.i →
      K.connection e.i x = (K.connection e.j ((Y₀).arrow e x)).compContinuousLinearMap
        (fderiv ℝ ((Y₀).arrow e) x) ∧
      K.bending e.i x = (K.bending e.j ((Y₀).arrow e x)).compContinuousLinearMap
        (fderiv ℝ ((Y₀).arrow e) x) from
    ⟨fun e x hx hs => (h e x hx hs).1,fun e x hx hs => (h e x hx hs).2⟩
  intro e x hx hs
  obtain ⟨b,hi,hj,hb,he⟩ := source_arrow hr e hx
  have hu : x ∈ smoothOpen hr₁ b.i := hi.symm ▸ (show x ∈ smoothOpen hr₁ e.i from hs.1.2)
  have hm : K.moment b.i x < turnRadius ^ 2 / 2 := by rw [hi]; exact K.strip_active e.i hs
  have h := fields_overlap hr K.waist K.J K.O K.plots K.atlas b hb hu hm
  change K.connection b.i x = (K.connection b.j ((Z₁).arrow b x)).compContinuousLinearMap
    (fderiv ℝ ((Z₁).arrow b) x) ∧
    K.bending b.i x = (K.bending b.j ((Z₁).arrow b x)).compContinuousLinearMap
      (fderiv ℝ ((Z₁).arrow b) x) at h
  rw [hi,hj,he.self_of_nhds,he.fderiv_eq] at h
  exact h

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
