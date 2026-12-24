import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicMajorant
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentOriented

/-! Separate the two damped endpoints from the undamped angular and curvature terms. -/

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

open Physical.Weak.Annuli
local notation "ρ₀" => Collision.Weight.squared (W₀ t) (sectionAt hr t)

private theorem flux_linear {d : ℕ} (Q A : Alt d 2) (ξ : RealModel d →L[ℝ] ℝ)
    (r : ℝ) (P : Alt d 1) :
    flux Q A (r • P) ξ = r * flux Q A P ξ := by
  have he : flux Q A 0 ξ = 0 := by
    simpa using flux_sub Q A P P ξ 1
  simpa [he] using flux_sub Q A 0 P ξ (-r)

theorem move_pole {d : ℕ} (Q T B : Alt d 2) (θ P : Alt d 1)
    (ξ : RealModel d →L[ℝ] ℝ) (m : ℝ) (ha : 0 < a) :
    flux (Q - m • T) (a • T) (a • θ) ξ - flux Q B P ξ =
      (flux (Q - m • T) (a • T) (a • θ - P) ξ +
        flux Q ((a - m) • T) P ξ - flux Q B P ξ) -
      a⁻¹ * (flux Q ((a - m) • T) (m • P) ξ - flux Q ((-m) • T) (m • P) ξ) := by
  have h := segment_split Q T P ξ m a
  simp only [flux_linear] at h
  have he := flux_sub (Q - m • T) (a • T) (a • θ) P ξ 1
  rw [one_smul,one_mul] at he
  rw [he,flux_linear Q _ ξ m,flux_linear Q _ ξ m]
  field_simp
  linarith only [h]

variable (S : K.PatchList) (k : ℕ) (ε : ℝ)

def undamped (l : b₀) (y : V) :=
  let i := i₀ l
  let Q := Ω₁ i y
  let T := K.innerBend S k i y
  let m := K.moment i y
  let P := K.chartPole i y
  let ξ := Annuli.normal (K.coreRadius i) y
  flux (Q - m • T) (a • T) (a • K.innerAngle S k i y - P) ξ +
    flux Q ((a - m) • T) P ξ - flux Q (K.capCurv ε i y) P ξ

theorem pole_split (l : b₀) (y : V) :
    let i := i₀ l
    let m := K.moment i y
    let T := K.innerBend S k i y
    let F := fun A => flux (Ω₁ i y) A (m • K.chartPole i y)
      (Annuli.normal (K.coreRadius i) y)
    K.poleError S k ε l y =
      K.undamped S k ε l y - a⁻¹ * (F ((a - m) • T) - F ((-m) • T)) :=
  move_pole _ _ _ _ _ _ _ K.positive

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
