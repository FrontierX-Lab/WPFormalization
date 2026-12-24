import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightPlateau
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightWeight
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

variable (H : Height (stable_succ hr)) (R ε : ℝ)

def heightAngle (i : J₀) (y : V) := heightWeight (hr := hr) H R i y • K.outerAngle ε i y

def heightBend (i : J₀) (y : V) :=
  realModelOneWedge (fderiv ℝ (heightWeight (hr := hr) H R i) y) (K.outerAngle ε i y) +
    heightWeight (hr := hr) H R i y • K.capCurv ε i y

variable (S : K.PatchList)

def collarHeightCap : AngleField (Y₀) (K.collar S) where
  angle := K.heightAngle H R ε
  bend := K.heightBend H R ε
  pair i y h := ((K.collarCap S ε).pair i y h).smul (height_smooth H R h.1.1)
  angle_change := by
    intro e y hy hm
    have hu : heightWeight (hr := hr) H R ((Y₀).source e) y =
        heightWeight (hr := hr) H R ((Y₀).target e) ((Y₀).arrow e y) :=
      (K.collarHeight H R S).change e y hy hm
    have h := (K.collarCap S ε).angle_change e y hy hm
    dsimp only [collarCap] at h
    rw [heightAngle, heightAngle, hu, h]
    rfl
  bend_change := by
    intro e y hy hm
    have hu := (K.collarHeight H R S).change e y hy hm
    have hv := (K.collarHeight H R S).chain (K.collar_open S) e y hy hm
      ((K.collar_change S e y hy).mp hm)
    have ha := (K.collarCap S ε).angle_change e y hy hm
    have hb := (K.collarCap S ε).bend_change e y hy hm
    dsimp only [collarCap, collarHeight] at hu hv ha hb
    rw [heightBend, heightBend, hu, hv, ha, hb]
    apply ContinuousAlternatingMap.ext
    intro z
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      realModelOneWedge_apply]
    rfl

theorem clear_height_cap {s : ℝ}
    (hε : ∀ (l : J₀) (y : V), y ∈ interior hr l →
      s ≤ K.moment l y → K.capCurv ε l y = 0 ∧ K.outerAngle ε l y = 0) (hR : 0 < R) :
    ∀ᶠ j in atTop, K.clearSide S (K.collarHeightCap H R ε S) j s := by
  filter_upwards [K.barrier_plateau H (2 * R)] with j hj i y hy h
  rcases h with hm | hd
  · obtain ⟨ha, hb⟩ := hε _ _ hy.1.1 hm
    have he (q : V →L[ℝ] ℝ) : realModelOneWedge q (0 : Alt d₀ 1) = 0 := by
      exact ContinuousAlternatingMap.ext fun z => by simp [realModelOneWedge_apply]
    simp only [collarHeightCap, heightAngle, heightBend, ha, hb, smul_zero, he, add_zero, and_self]
  have hz := height_off H R hR hy.1.1
    (lt_of_not_ge fun h => hd (hj i y hy.1.1 h).2)
  simp only [collarHeightCap, heightAngle, heightBend, hz.self_of_nhds, hz.fderiv_eq, fderiv_zero,
    Pi.zero_apply, zero_smul, Surgery.one_zero, add_zero, and_self]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
