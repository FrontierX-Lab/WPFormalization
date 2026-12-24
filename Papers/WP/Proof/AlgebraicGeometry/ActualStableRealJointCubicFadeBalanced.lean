import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePhaseTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeReduced

/-! Eliminate the angular pole from the highest derivative of the scalar cutoff. -/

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

local notation "C" => Fin (Exists.choose (finite hr))

local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)


local notation "W₂" => heightWeight (hr := hr)

variable (H : Height (stable_succ hr)) (S : K.PatchList)

open Physical.Weak.RingFlux

def balancedBand (R ε s : ℝ) (l : C) (y : V) :=
  (W₂) H R (i₀ l) y * K.bandDefect ε s l y + K.phaseTest H S R s l y

set_option maxHeartbeats 2000000 in
-- The largest scalar derivative sees only the regular angular remainder and a height edge.
theorem balanced_band_turn {R : ℝ} (hR : 0 < R) (ε s : ℝ) (l : C) (y τ : V)
    (hy : y ∈ K.collar S (i₀ l)) (hn : liouville ((Q₁) (i₀ l) y) ≠ 0)
    (hQ : ∀ v, ((Q₁) (i₀ l) y) ![τ, v] = -fderiv ℝ (K.moment (i₀ l)) y v) :
    let i := i₀ l
    let Q := (Q₁) i y
    let E := -(localized hr t ε).curvature.val i y
    let β := collisionAngular hr t ε i y
    let m := K.moment i y
    let u := (W₂) H R i
    let f := deriv (rise s)
    K.balancedBand H S R ε s l y = (W₁).weight l y *
      ((K.globalShift S i y * fderiv ℝ u y τ - u y * K.unitRemainder S ε i y τ) *
        (deriv f m * liouville Q) -
        u y * f m * ((β ![τ] - 1) * deriv (fun z : ℝ => liouville (Q + z • E)) 0 +
          flux Q 0 β (capSlot E τ))) := by
  intro i Q E β m u f
  have ht := (K.unit_direction S hy.1 hy.2.2 hn hQ).1
  have hd : fderiv ℝ ((K.heightPhase H S R).val i) y τ =
      u y * fderiv ℝ (K.globalShift S i) y τ +
        K.globalShift S i y * fderiv ℝ u y τ := by
    have h := fderiv_fun_mul ((height_smooth H R hy.1.1).differentiableAt one_ne_zero)
      ((K.globalShift_smooth S hy.2).differentiableAt one_ne_zero)
    change fderiv ℝ (fun z => u z * K.globalShift S i z) y τ = _
    rw [h]
    rfl
  have hw : ((V₀).normalized S₀ l).realWeight y = (W₁).weight l y := rfl
  rw [balancedBand, K.phase_test_turn H S hR hy hQ, hd, bandDefect,
    sub_eq_neg_add (K.heightCapFlux 0 ε (deriv (rise s)) l y),
    K.height_cap_error ε (rise s) l y τ hQ, hw]
  change K.unitAngle S i y ![τ] = 1 at ht
  have he : K.baseDensity (deriv (deriv (rise s))) l y =
      deriv f m * ((W₁).weight l y * liouville Q) := rfl
  rw [he,unitRemainder,ht]
  unfold f m β E Q u i
  ring

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
