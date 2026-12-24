import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleMultiple
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularPolarization

/-! Compare the angular term of the level integral on the whole physical annulus. -/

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


def outerAngle (_K : MeasuredCut hr t a) (ε : ℝ) (i : J₀) :=
  a • collisionAngular hr t ε i

theorem outer_deriv (ε : ℝ) (hx : x ∈ (Y₀).chart i)
    (hs : (sectionAt hr t).coord i x ≠ 0) :
    extDeriv (K.outerAngle ε i) x = K.capCurv ε i x := by
  have he : extDeriv (collisionAngular hr t ε i) x =
      -(localized hr t ε).curvature.val i x :=
    (W₀ t).angle_deriv (sectionAt hr t) (localized hr t ε) hx hs
  rw [outerAngle,extDeriv_smul,he,smul_neg]
  rfl

theorem radial_curvature {δ ε : ℝ} (hd : 0 < δ) (he : 2 * δ ≤ ε)
    (hx : x ∈ (Y₀).chart i) (hs : (sectionAt hr t).coord i x ≠ 0) :
    K.capCurv δ i x = (1 - K.radialCut δ i x) • K.capCurv ε i x -
      realModelOneWedge (fderiv ℝ (K.radialCut δ i) x) (K.outerAngle ε i x) := by
  have hg : K.outerAngle δ i =ᶠ[𝓝 x] fun y =>
      (1 - K.radialCut δ i y) • K.outerAngle ε i y := by
    filter_upwards [((Y₀).chartOpen i).eventually_mem hx] with y hy
    rw [outerAngle,outerAngle,Pi.smul_apply,Pi.smul_apply,K.radial_multiple hd he hy,
      smul_comm]
  have hu := (K.radial_smooth δ hx).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ (K.outerAngle ε i) x :=
    (((W₀ t).angle_smooth (sectionAt hr t) (localized hr t ε) hx hs).const_smul
      a).differentiableAt (by simp)
  rw [← K.outer_deriv δ hx hs,hg.extDeriv_eq,
    realModel_extDeriv_fun_smul (fun y => 1 - K.radialCut δ i y) (K.outerAngle ε i)
      x (hu.const_sub 1) hv,K.outer_deriv ε hx hs,(hu.hasFDerivAt.const_sub 1).fderiv]
  have hn (q : V →L[ℝ] ℝ) (w : Alt d₀ 1) :
      realModelOneWedge (-q) w = -realModelOneWedge q w := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp [realModelOneWedge_apply,Finset.sum_neg_distrib]
  rw [hn]
  exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
