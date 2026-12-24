import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseChange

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

variable {σ : PositiveInternalCuffLengths g (n + 1) →
    MarkedClass (actualWPPeripheral g (n + 1) (stable_succ hr)) 0}
    (hσ : WaistSection (actualWPPants g (n + 1) (stable_succ hr)) σ)
    (J : Identification g (actualBorderedInversePrecompositionAction
      (actualWPPeripheral g (n + 1) (stable_succ hr)) 0
      (actualGeometricMarkingGroup (actualWPPeripheral g (n + 1) (stable_succ hr)))))
    (O : OrbifoldMeasureCharts (actualWPPeripheral g (n + 1) (stable_succ hr))
      (sectionFN (actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)) hσ)
      (actualGeometricMarkingGroup (actualWPPeripheral g (n + 1) (stable_succ hr)))
      (actualBorderedInversePrecompositionAction
        (actualWPPeripheral g (n + 1) (stable_succ hr)) 0
        (actualGeometricMarkingGroup (actualWPPeripheral g (n + 1) (stable_succ hr))))
      (actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)))
    {p q : Fin (n + 1)}
local notation "L₁" => J.point hr₁ (sectionFN (F₁) hσ) O

local notation "X" => charts hr₁

theorem moduli_overlap (e : (charts hr₁).A) {x : V} (hx : x ∈ (X).C.overlap e)
    (hs : x ∈ smoothOpen hr₁ ((X).C.source e)) :
    L₁ ((X).C.source e) x = L₁ ((X).C.target e) ((X).C.arrow e x) := by
  let y : (X).C.chart ((X).C.source e) := ⟨x,(X).C.overlapSub e hx⟩
  let z : (X).C.chart ((X).C.target e) := ⟨(X).C.arrow e x,(X).C.mapsTo e hx⟩
  obtain ⟨b⟩ := ((charts hr₁).comparison _ _ y z).mpr ⟨e,rfl,rfl,hx,rfl⟩
  have ht := (smooth_arrow hr₁ e hx).mp hs
  rw [J.point_eq hr₁ (sectionFN (F₁) hσ) O hs,J.point_eq hr₁ (sectionFN (F₁) hσ) O ht,
    J.classify]
  exact ⟨b⟩

theorem fields_overlap {α : J₀ → V → Alt d₀ 2}
    (hB : Recharts (hr := hr₁) (C₁) J α)
    (A : TurnAtlas hr₁ p q) (e : (charts hr₁).A) {x : V} (hx : x ∈ (X).C.overlap e)
    (hs : x ∈ smoothOpen hr₁ ((X).C.source e))
    (ha : pairMoment p q (L₁ ((X).C.source e) x) < turnRadius ^ 2 / 2) :
    let f := A.forms (L₁ ((X).C.source e)) x
    let g := A.forms (L₁ ((X).C.target e)) ((X).C.arrow e x)
    let r := fderiv ℝ ((X).C.arrow e) x
    f.1 = g.1.compContinuousLinearMap r ∧ f.2 = g.2.compContinuousLinearMap r := by
  obtain ⟨m,hm,he⟩ := chart_lift hr hσ J O hB _ _ ((smooth_arrow hr₁ e hx).mp hs)
  have hc := ((X).C.smooth e).contDiffAt ((X).C.overlapOpen e |>.mem_nhds hx)
  refine A.forms_change hm ?_ (hc.of_le (by simp)) he ?_
  · rw [moduli_overlap hr hσ J O e hx hs,he.self_of_nhds] at ha
    exact ha
  filter_upwards [((X).C.overlapOpen e).eventually_mem hx,(smooth_open hr₁ _).eventually_mem hs]
    with y hy hz using moduli_overlap hr hσ J O e hy hz

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
