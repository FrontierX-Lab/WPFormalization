import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeMoment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseTurnChange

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

theorem cut_overlap {α : J₀ → V → Alt d₀ 2}
    (hB : Recharts (hr := hr₁) (C₁) J α)
    (hs : 2 < 2 * g + (n - 1)) (hp : p ≠ q)
    {a : ℝ} (ha : a ≤ (turnRadius / 2) ^ 2 / 2)
    (A : TurnAtlas hr₁ p q) {δ} (hd : Shrinks (hr := hr₁) a δ)
    (j : ℕ) (e : (X).A) {x : V} (hx : x ∈ (X).C.overlap e)
    (hu : x ∈ smoothOpen hr₁ ((X).C.source e)) :
    let θ := fun i y => (A.forms (L₁ i) y).1
    let H := fun i y => (A.forms (L₁ i) y).2
    let η := fun i => circle a (pairMoment p q ∘ L₁ i) (δ i j) (θ i)
    let B := fun i => turn a (pairMoment p q ∘ L₁ i) (δ i j) (θ i) (H i)
    let i := (X).C.source e
    let k := (X).C.target e
    let r := (X).C.arrow e
    η i x = (η k (r x)).compContinuousLinearMap (fderiv ℝ r x) ∧
      B i x = (B k (r x)).compContinuousLinearMap (fderiv ℝ r x) := by
  have hv := (smooth_arrow hr₁ e hx).mp hu
  have hc := ((X).C.smooth e).contDiffAt ((X).C.overlapOpen e |>.mem_nhds hx)
  have hl := ((X).C.overlapOpen e).eventually_mem hx
  have hm := (smooth_open hr₁ _).eventually_mem hu
  refine turn_change a (hc.differentiableAt (by simp)) ?_ ?_ (hd.2.1 _ x hu j).1
    ((hd.2.1 _ _ hv j).2.2.differentiableAt (by simp)) ?_
  · filter_upwards [hl,hm] with y hy hz using
      congrArg (pairMoment p q) (moduli_overlap hr hσ J O e hy hz)
  · filter_upwards [hl,hm] with y hy hz using hd.2.2.2 e y hy hz j
  intro ht
  change pairMoment p q (L₁ ((X).C.source e) x) < a at ht
  refine ⟨chart_moment hr hσ J O hB hs hp ha hv ?_,fields_overlap hr hσ J O hB A e hx hu ?_⟩
  · rwa [← moduli_overlap hr hσ J O e hx hu]
  exact ht.trans_le (ha.trans (by nlinarith [turnRadius_pos]))

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
