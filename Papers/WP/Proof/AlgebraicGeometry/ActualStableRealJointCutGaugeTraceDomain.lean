import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeTraceUnit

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

def unitRegion (S : K.PatchList) (i : J₀) :=
  {x | x ∈ interior hr i ∧ K.weightTotal S i x ≠ 0}

theorem unit_open (S : K.PatchList) (i : J₀) : IsOpen (K.unitRegion S i) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  exact Filter.inter_mem ((interior_open hr i).mem_nhds hy.1)
    ((K.weightTotal_smooth S i hy.1).continuousAt.eventually_ne hy.2)

theorem unit_change (S : K.PatchList) (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e) :
    x ∈ K.unitRegion S (s₀ e) ↔ (a₀ e) x ∈ K.unitRegion S (t₀ e) := by
  simp only [unitRegion,Set.mem_ofPred_eq,interior_on_arrow hr e x hx,K.weightTotal_change S e hx]

theorem unit_compatible (S : K.PatchList) :
    CompatibleOn (Y₀) (K.unitRegion S) (K.unitAngle S) ∧
    CompatibleOn (Y₀) (K.unitRegion S) (K.unitBend S) := by
  constructor
  · intro e y hy hm
    unfold unitAngle divideAngle
    rw [K.weightTotal_change S e hy,(K.total_compatible S).1 e y hy hm.1]
    rfl
  intro e y hy hm
  have h := (K.unit_change S e y hy).mp hm
  let f := fun i z => (K.weightTotal S i z)⁻¹
  have hf : f (s₀ e) =ᶠ[𝓝 y] f (t₀ e) ∘ (a₀ e) := by
    filter_upwards [((Y₀).overlapOpen e).eventually_mem hy] with z hz
    exact congrArg Inv.inv (K.weightTotal_change S e hz)
  have hg : DifferentiableAt ℝ (f (t₀ e)) ((a₀ e) y) :=
    ((K.weightTotal_smooth S _ h.1).inv h.2).differentiableAt one_ne_zero
  have hj := (((Y₀).smooth e).contDiffAt (((Y₀).overlapOpen e).mem_nhds hy)).differentiableAt
    (by simp)
  unfold unitBend divideBend
  rw [show fderiv ℝ (fun z => (K.weightTotal S (s₀ e) z)⁻¹) y = _ from hf.fderiv_eq,
    fderiv_comp y hg hj,K.weightTotal_change S e hy,(K.total_compatible S).1 e y hy hm.1,
    (K.total_compatible S).2 e y hy hm.1]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,realModelOneWedge_apply]
  rfl

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
