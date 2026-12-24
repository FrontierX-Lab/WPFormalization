import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePhaseZero
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentContraction

/-! Evaluate the exact correction against the physical Hamiltonian turn. -/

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

variable {l : Fin (Exists.choose (finite hr))}
variable {y τ : RealModel (WP.dimension g (n + 1))}

theorem phase_test_turn {R s : ℝ} (hR : 0 < R) (hy : y ∈ K.collar S (i₀ l))
    (hQ : ∀ v, ((Q₁) (i₀ l) y) ![τ, v] = -fderiv ℝ (K.moment (i₀ l)) y v) :
    K.phaseTest H S R s l y = K.baseDensity (deriv (deriv (rise s))) l y *
      fderiv ℝ ((K.heightPhase H S R).val (i₀ l)) y τ := by
  have hi := hy.1.1
  have hm := (K.strip_smooth _ hy.1).differentiableAt one_ne_zero
  simp only [phaseTest, normal, Pi.zero_apply, add_zero, sub_self, mul_zero]
  by_cases hh : H.value (i₀ l) y < 3 * R
  · have he : K.heightCapTest H (3 * R) (deriv (rise s)) (i₀ l) =ᶠ[𝓝 y]
        deriv (rise s) ∘ K.moment (i₀ l) := by
      have hc := (H.smooth (i₀ l)).contDiffAt ((smooth_open hr₁ (i₀ l)).mem_nhds hi.2)
      filter_upwards [K.height_cap_germ H (3 * R) (deriv (rise s)) _ hi,
        hc.continuousAt.eventually (gt_mem_nhds hh)] with z hz hu
      rw [hz,Pi.mul_apply,heightWeight,rise_left (by positivity) hu.le,sub_zero,one_mul]
    have hf := ((rise_first_smooth s).differentiable one_ne_zero
      (K.moment (i₀ l) y)).hasDerivAt.comp_hasFDerivAt y hm.hasFDerivAt
    rw [he.fderiv_eq, hf.fderiv, flux_smul, cap_stationary _ _ _ τ hQ]
    change _ * (_ * (fderiv ℝ ((K.heightPhase H S R).val (i₀ l)) y τ *
      liouville ((Q₁) (i₀ l) y))) =
      deriv (deriv (rise s)) (K.moment (i₀ l) y) *
        ((W₁).weight l y * liouville ((Q₁) (i₀ l) y)) * _
    ring
  have he : (K.heightPhase H S R).val (i₀ l) =ᶠ[𝓝 y] 0 := by
    filter_upwards [height_off H R hR hi (by linarith)] with z hz
    simp only [heightPhase, hz, Pi.zero_apply, zero_mul]
  have hz : Weak.df ((K.heightPhase H S R).val (i₀ l)) y = 0 := by
    rw [Weak.df, he.fderiv_eq, fderiv_zero, Pi.zero_apply]
    exact ContinuousAlternatingMap.ext fun _ => rfl
  rw [hz, he.fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply,
    mul_zero]
  have h := flux_angle_smul ((Q₁) (i₀ l) y) 0 (0 : Alt d₀ 1)
    (fderiv ℝ (K.heightCapTest H (3 * R) (deriv (rise s)) (i₀ l)) y) 0
  simpa only [zero_smul, zero_mul, mul_zero] using congrArg ((W₁).weight l y * ·) h

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
