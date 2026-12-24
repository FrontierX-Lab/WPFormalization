import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistSideCap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentCorner
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCollarTest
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

variable (S : K.PatchList) (k : ℕ) (b ε : ℝ) (v : ℕ)

def collarSide : TestField (Y₀) (K.collar S) where
  val := K.barrier v
  regular i y hy := (K.sideWeight v).regular i y hy.1
  change e y hy hm := (K.sideWeight v).change e y hy hm.1

def sideCorner (i : J₀) (y : V) (ξ : V →L[ℝ] ℝ) :=
  cornerError (Ω₁ i y) (K.joinedBend S k b i y) (K.sideBend v ε i y)
    (K.joined S k b i y) (K.sideAngle v ε i y) (fderiv ℝ (K.moment i) y) ξ (a - K.moment i y)

def sideCornerSample (j : ℕ) (δ s : ℝ) (l : b₀) (y : V) :=
  (W₁).weight l y * K.sideCorner S k b ε v (i₀ l) y
    (fderiv ℝ (K.radialTest S j δ s (i₀ l)) y)

theorem side_corner_stokes (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (j : ℕ) {δ s r : ℝ} (hd : 0 < δ) (hs : 0 < s) (hu : 2 * s < r)
    (hr' : r ≤ a / 4)
    (hc : ∀ (i : J₀) (x : V), x ∈ K.strip i → K.moment i x < r → x ∈ K.unitRegion S i)
    (hw : ∀ (i : J₀) (y : V), y ∈ interior hr i →
      r / 2 ≤ K.moment i y → K.radialCut δ i y = 1) :
    Vanishing (K.sideCornerSample S k b ε v j δ s) := by
  let D := K.collarTest S hK hT j hd hs hu hr' hc hw
  exact corner_vanish D (K.collarClosed S) (K.collarTurn S k b)
    (RingFlux.mul D (K.collarSide S v) (K.collarCap S ε)) (K.collarMoment S) a

theorem side_corner_kill {j : ℕ} (hj : 2 * shieldSize j ≤ shieldSize v)
    (hx : x ∈ K.collar S i) :
    K.sideCorner S k b ε v i x (fderiv ℝ (K.barrier j i) x) = 0 :=
  K.side_corner j v hj ε hx.1.1 _ _ _ _ _

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
