import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePatchCompatible
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePatchCollapse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhasePatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleOrbitLimit

/-! Lifted turns agree on atlas overlaps at smooth old base collisions. -/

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


open Cycles


open CategoryTheory
local notation "Y₂" i:max x:max => Pieces.curve (domains hr₁) i (c₁ x)
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)

theorem patch_arrow (hK : ActualReflection hr₁ K.J)
    (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e)
    (hz : (sectionAt hr t).coord ((Y₀).source e) x = 0)
    (hs : Smooth (Y₁((Y₀).source e)x).prestable.projection)
    (p : K.PhasePatch ((Y₀).source e)) (q : K.PhasePatch ((Y₀).target e)) :
    ∀ᶠ y in 𝓝 x, y ∈ p.domain → (Y₀).arrow e y ∈ q.domain →
      y ∈ interior hr ((Y₀).source e) →
      ∀ s, q.orbit ((Y₀).arrow e y) s = (Y₀).arrow e (p.orbit y s) := by
  let i := (Y₀).source e
  have hc : x ∈ (Y₀).chart i := (Y₀).overlapSub e hx
  have hz' : (sectionAt hr t).coord i ((c₁).symm (c₁ x)) = 0 := by
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hfree := collision_free hr i (x := c₁ x) hc t hz'
  have hn : ∀ᶠ z in 𝓝 x, z ∈ (Y₀).overlap e ∧
      (Smooth (Y₂ i z).prestable.projection → Subsingleton (Y₂ i z ⟶ Y₂ i z)) :=
    (((Y₀).overlapOpen e).eventually_mem hx).and
      ((c₁).continuous.continuousAt.eventually hfree)
  filter_upwards [K.patch_collapse hK i x hc hz hs p _ hn] with y hy hd hd' hi
  refine K.patch_compatible e p q y hd hd' hi ?_
  intro s
  exact ⟨(hy hd hi s).1,(hy hd hi s).2 (((K.patch_turn i p y hd hi).2.2 s).1.2.2)⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
