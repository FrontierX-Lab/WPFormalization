import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePatchChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetCompatible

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

local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Q₁" => K.N.metrics.curvature 0

open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))


variable {i : Index (families (stable_succ hr))} {x τ : RealModel (WP.dimension g (n + 1))}

open Cycles

local notation "s₀" e:max => OpenSmoothChartArrows.source (Y₀) e
local notation "t₀" e:max => OpenSmoothChartArrows.target (Y₀) e
local notation "a₀" e:max => OpenSmoothChartArrows.arrow (Y₀) e
local notation "d₁" e:max x:max => fderiv ℝ (a₀ e) x

def traceAngle (p : K.PhasePatch i) := sheetForm hr i p.weight (K.patchAngle p)
def traceBend (p : K.PhasePatch i) := sheetForm hr i p.weight (K.patchCurvature p)

theorem trace_compatible (p : K.PhasePatch i) :
    CompatibleOn (Y₀) (interior hr) (K.traceAngle p) ∧
    CompatibleOn (Y₀) (interior hr) (K.traceBend p) :=
  ⟨sheetForm_compatible hr i p.weight (K.weight_compact p) (K.weight_inside p)
    (K.patchAngle p) (fun _ hx => (K.patch_pair p hx).1)
    (fun _ _ hz => (K.patch_zero p hz).1),
   sheetForm_compatible hr i p.weight (K.weight_compact p) (K.weight_inside p)
    (K.patchCurvature p) (fun _ hx => (K.patch_pair p hx).2.1)
    (fun _ _ hz => (K.patch_zero p hz).2)⟩

theorem trace_expansion (p : K.PhasePatch i) (j : J₀) (hx : x ∈ interior hr j) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Arrow S₀),
      (∀ l, (Y₀).source (e l) = j ∧ (Y₀).target (e l) = i ∧ x ∈ (Y₀).overlap (e l) ∧
        (Y₀).arrow (e l) x ∈ tsupport p.weight ∧ (Y₀).arrow (e l) x ∈ interior hr i) ∧
      ∀ᶠ y in 𝓝 x,
        K.traceWeight p j y = ∑ l, p.weight ((Y₀).arrow (e l) y) ∧
        K.traceAngle p j y = ∑ l, (K.patchAngle p ((Y₀).arrow (e l) y)).compContinuousLinearMap
          (fderiv ℝ ((Y₀).arrow (e l)) y) ∧
        K.traceBend p j y = ∑ l, (K.patchCurvature p ((Y₀).arrow (e l) y)).compContinuousLinearMap
          (fderiv ℝ ((Y₀).arrow (e l)) y) := by
  obtain ⟨J,hJ,e,he,h⟩ := sheetForm_local hr i p.weight (K.weight_compact p)
    (K.weight_inside p) j x hx
  refine ⟨J,hJ,e,fun l => ?_,?_⟩
  · obtain ⟨hs,ht,ho,hs'⟩ := he l
    exact ⟨hs,ht,ho,hs',(h.self_of_nhds.1 l).2⟩
  filter_upwards [h] with y hy
  exact ⟨hy.2.1,hy.2.2 1 (K.patchAngle p) (fun _ hz => (K.patch_pair p hz).1)
    (fun _ _ hz => (K.patch_zero p hz).1),hy.2.2 2 (K.patchCurvature p)
    (fun _ hz => (K.patch_pair p hz).2.1) (fun _ _ hz => (K.patch_zero p hz).2)⟩

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
