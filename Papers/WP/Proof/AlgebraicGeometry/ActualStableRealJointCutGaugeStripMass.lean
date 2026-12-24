import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripFields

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

set_option maxHeartbeats 900000 in
-- The restriction to the smaller chart must preserve the same primitive and both densities.
theorem strip_mass (Q : J₀ → V → Alt d₀ 2)
    (η : J₀ → V → Alt d₀ 1) (A : J₀ → V → Alt d₀ 2)
    (hq : ∀ i, ∀ x ∈ interior hr i, Differentials (Q i) 0 x)
    (hQ : CompatibleOn (Y₀) (interior hr) Q) (he : WeakPair hr η A)
    (ht : ∀ i, ∀ x ∈ K.strip i, ∃ᶠ y in 𝓝 x,
      Direction (Q i y) (Q i y + A i y) (K.bending i y) (K.connection i y)
        (η i y) (fderiv ℝ (K.moment i) y) (-K.moment i y))
    (χ : ℕ → J₀ → V → ℝ) (hc : DenseTransverse (Y₀) (interior hr) K.strip
      Q A K.bending η K.connection K.moment χ)
    (hi : finiteDensity hr Q) (hj : finiteDensity hr (Q + A)) :
    totalDensity hr (Q + A) = totalDensity hr Q :=
  mass_pair_dense (Y₀) (FiniteCover.tracePartition S₀ V₀) (FiniteCover.exchange S₀ V₀ V₀)
    (interior hr) (interior_on_arrow hr) Q η A hq he.2.2 hQ he.1 he.2.1 K.strip
    (fun _ _ hy => hy.1) (show 0 < a / 4 by have := K.positive; positivity)
    K.moment (interior_open hr) (small_full hr) (fun i _ => K.strip_smooth i)
    (fun i _ => K.off_strip i) K.strip_open K.strip_change (fun _ => K.moment_measurable _)
    (fun i _ => K.moment_pos i) K.moment_change K.connection K.bending
    (fun i _ => K.strip_pair i) K.strip_fields.1 K.strip_fields.2
    (fun s => -s) continuous_id.neg (neg_zero : -(0 : ℝ) = 0) ht χ hc hi hj

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
