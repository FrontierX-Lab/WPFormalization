import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistSideMask
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistSideField
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleEndpointFlux
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryHeightStrict
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAnglePhysicalExact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCompactBarrier

/-! Invariant tests on an annulus bounded by two positive moment levels. -/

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


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}


open RingFlux
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Cₛ" => TestField (Y₀) K.strip
local notation "Pₛ" => AngleField (Y₀) K.strip

variable (H : Height (stable_succ hr)) (R : ℝ)

def heightWeight (i : J₀) (y : V) := 1 - rise R (H.value i y)

theorem height_bound (i : J₀) (x : V) :
    heightWeight (hr := hr) H R i x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem height_one (i : J₀) (x : V) :
    ∀ᶠ r : ℝ in atTop, heightWeight (hr := hr) H r i x = 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (H.value i x)]
    with r hr' hx
  rw [heightWeight, rise_left hr' hx, sub_zero]

theorem height_smooth (hx : x ∈ interior hr i) :
    ContDiffAt ℝ 1 (heightWeight (hr := hr) H R i) x := by
  have hs : ContDiffAt ℝ 1 (H.value i) x :=
    ((H.smooth i).contDiffAt ((smooth_open hr₁ i).mem_nhds hx.2)).of_le (by simp)
  exact contDiffAt_const.sub ((rise_smooth R).contDiffAt.comp x hs)

theorem height_off (hR : 0 < R) (hx : x ∈ interior hr i) (hm : 2 * R < H.value i x) :
    heightWeight (hr := hr) H R i =ᶠ[𝓝 x] 0 := by
  have hs := (H.smooth i).contDiffAt ((smooth_open hr₁ i).mem_nhds hx.2)
  filter_upwards [hs.continuousAt.eventually (lt_mem_nhds hm)] with y hy
  rw [heightWeight, rise_right hR hy.le, sub_self, Pi.zero_apply]

theorem height_speed (hx : x ∈ interior hr i) :
    fderiv ℝ (heightWeight (hr := hr) H R i) x =
      -(deriv (rise R) (H.value i x)) • fderiv ℝ (H.value i) x := by
  have hm := ((H.smooth i).contDiffAt
    ((smooth_open hr₁ i).mem_nhds hx.2)).differentiableAt (by simp)
  have hr' := ((rise_smooth R).differentiable one_ne_zero (H.value i x)).hasDerivAt
  rw [neg_smul]
  exact ((hr'.comp_hasFDerivAt x hm.hasFDerivAt).const_sub 1).fderiv

variable (S : K.PatchList)

def collarHeight : TestField (Y₀) (K.collar S) where
  val := heightWeight (hr := hr) H R
  regular _ _ hy := height_smooth H R hy.1.1
  change e y hy hm := congrArg (fun z => 1 - rise R z) (small_height hr H e y hy hm.1.1)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
