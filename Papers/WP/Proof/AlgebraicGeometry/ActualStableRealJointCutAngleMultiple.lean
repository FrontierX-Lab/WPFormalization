import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularForm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleRadial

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


def radialCut (_K : MeasuredCut hr t a) (δ : ℝ) (i : J₀) :=
  ((W₀ t).outside (sectionAt hr t) δ).weight i

theorem radial_smooth (δ : ℝ) (hx : x ∈ (Y₀).chart i) :
    ContDiffAt ℝ ∞ (K.radialCut δ i) x :=
  Real.smoothTransition.contDiff.contDiffAt.comp x
    (((W₀ t).scaled_smooth (sectionAt hr t) δ i).contDiffAt (((Y₀).chartOpen i).mem_nhds hx))

theorem radial_above {δ : ℝ} (hd : 0 < δ)
    (hy : δ / 2 ≤ (W₀ t).squared (sectionAt hr t) i x) :
    K.radialCut δ i x = 1 := by
  have h : 1 ≤ (W₀ t).scaled (sectionAt hr t) δ i x := by
    unfold Collision.Weight.scaled
    rw [div_mul_eq_mul_div,le_sub_iff_add_le,le_div_iff₀ hd]
    linarith
  exact Real.smoothTransition.one_of_one_le h

theorem radial_multiple {δ ε : ℝ} (hd : 0 < δ) (he : 2 * δ ≤ ε)
    (hx : x ∈ (Y₀).chart i) :
    collisionAngular hr t δ i x =
      (1 - K.radialCut δ i x) • collisionAngular hr t ε i x := by
  have h : collisionAngular hr t δ i x =
      (1 - K.radialCut δ i x) • Collision.Weight.angle (sectionAt hr t) (E₀ t) i x :=
    angular_multiple (W₀ t) (sectionAt hr t) (E₀ t) δ i x
  rw [h]
  rcases le_or_gt (δ / 2) ((W₀ t).squared (sectionAt hr t) i x) with hy|hy
  · rw [K.radial_above hd hy,sub_self,zero_smul,zero_smul]
  have hp : 0 < ε := by linarith
  have hc : x ∈ K.capCore ε i :=
    ⟨hx,show (W₀ t).squared (sectionAt hr t) i x < ε / 4 by linarith⟩
  unfold collisionAngular Collision.Weight.angle
  rw [(K.core_form hp hc).self_of_nhds]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
