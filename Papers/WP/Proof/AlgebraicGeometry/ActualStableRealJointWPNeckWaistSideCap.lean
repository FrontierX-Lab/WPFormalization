import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentBridge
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

def sideWeight (k : ℕ) : Cₛ where
  val := K.barrier k
  regular i _ hy := (K.shield_regular (shieldSize_bounds k).1
    ((shieldSize_bounds k).2.trans (by norm_num)) i hy.1).1
  change e y hy hm := K.shield_change _ e y hy hm.1

def sideAngle (k : ℕ) (ε : ℝ) (i : J₀) (y : V) :=
  K.barrier k i y • K.outerAngle ε i y

def sideBend (k : ℕ) (ε : ℝ) (i : J₀) (y : V) :=
  realModelOneWedge (fderiv ℝ (K.barrier k i) y) (K.outerAngle ε i y) +
    K.barrier k i y • K.capCurv ε i y

theorem side_pair (k : ℕ) (ε : ℝ) (hx : x ∈ K.strip i) :
    Differentials (K.sideAngle k ε i) (K.sideBend k ε i) x := by
  have h := residue_weak hr t (-a) ε i hx.1.1 hx.1.2
  rw [neg_neg, neg_smul] at h
  exact h.smul ((K.sideWeight k).regular i x hx)

theorem side_corner (j k : ℕ) (hj : 2 * shieldSize j ≤ shieldSize k)
    (ε : ℝ) (hx : x ∈ interior hr i) (Q T : Alt d₀ 2) (θ : Alt d₀ 1)
    (ζ : V →L[ℝ] ℝ) (v : ℝ) :
    cornerError Q T (K.sideBend k ε i x) θ (K.sideAngle k ε i x) ζ
      (fderiv ℝ (K.barrier j i) x) v = 0 := by
  rcases K.nested hx hj with h | h
  · simp only [cornerError, Weak.triangle, h, flux_zero, sub_zero]
  have he : K.sideAngle k ε i x = 0 ∧ K.sideBend k ε i x = 0 := by
    simp only [sideAngle, sideBend, h.self_of_nhds, h.fderiv_eq, fderiv_zero, Pi.zero_apply,
      zero_smul, Surgery.one_zero, add_zero, and_self]
  have hz := flux_angle_smul Q 0 (0 : Alt d₀ 1) (fderiv ℝ (K.barrier j i) x) 0
  rw [zero_smul, zero_mul] at hz
  simp only [he.1, he.2, cornerError, Weak.triangle, hz, add_zero, zero_add, sub_zero,
    sub_self]

theorem side_flux (k : ℕ) (ε : ℝ) (i : J₀) (x : V) (ξ : V →L[ℝ] ℝ) :
    flux (Ω₁ i x) (K.sideBend k ε i x) (K.sideAngle k ε i x) ξ =
      flux (Ω₁ i x) (K.barrier k i x • K.capCurv ε i x)
        (K.barrier k i x • K.outerAngle ε i x) ξ := by
  rw [sideBend, sideAngle, flux_angle_smul, along_angle, flux_angle_smul]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
