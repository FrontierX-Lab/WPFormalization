import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightSuccess
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistBridgeBound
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


open Physical.Weak.Annuli

variable (H : Height (stable_succ hr)) (S : K.PatchList)
local notation "W₂" => heightWeight (hr := hr) H

def heightZone (R : ℝ) (k : ℕ) : Prop :=
  ∀ i, ∀ y ∈ interior hr i, H.value i y ≤ 2 * R →
    K.barrier k i y = 1 ∧ fderiv ℝ (K.barrier k i) y = 0

theorem height_zone_sequence (r : ℕ → ℝ) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ v, K.heightZone H (r v) (k v) := by
  have h (v : ℕ) := ((eventually_ge_atTop v).and (K.barrier_plateau H (2 * r v))).exists
  choose k hk using h
  exact ⟨k, tendsto_atTop_mono (f := id) (fun v => (hk v).1) tendsto_id,
    fun v => (hk v).2⟩

def heightError (R ε δ : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  let v := a - K.moment i y
  ((V₀).normalized S₀ l).realWeight y *
    gradientFlux (Ω₁ i y) (v • K.unitBend S i y) ((W₂) R i y • K.capCurv ε i y)
      (v • K.unitAngle S i y) (K.outerAngle ε i y) (fderiv ℝ (K.radialCut δ i) y)
      (fderiv ℝ ((W₂) R i) y)

def trimmedFlux (R ε δ : ℝ) (k : ℕ) (l : b₀) (y : V) :=
  let i := i₀ l
  let m := K.moment i y
  let ξ := fderiv ℝ (K.radialCut δ i) y
  let θ := K.innerAngle S k i y
  let T := K.innerBend S k i y
  let u := (W₂) R i y
  ((V₀).normalized S₀ l).realWeight y *
    (bridge (Ω₁ i y) T (u • K.capCurv ε i y) θ (u • K.outerAngle ε i y)
      (fderiv ℝ (K.moment i) y) ξ (a - m) -
      flux (Ω₁ i y) ((-m) • T) ((-m) • θ) ξ)

theorem height_error_split {R : ℝ} (hR : 0 < R) (ε δ : ℝ) {k : ℕ}
    (hk : K.heightZone H R k) (l : b₀) :
    K.endpointFlux S (K.collarHeightCap H R ε S) k δ l =ᵐ[volume]
      K.trimmedFlux H S R ε δ k l + K.heightError H S R ε δ l := by
  filter_upwards [small_full hr l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · change ((V₀).normalized S₀ l).realWeight y * _ = _
    simp only [Pi.add_apply, trimmedFlux, heightError, hw, zero_mul, add_zero]
  change ((V₀).normalized S₀ l).realWeight y * K.endpointValue S _ k _ y _ = _
  simp only [Pi.add_apply, endpointValue, collarHeightCap, heightBend, heightAngle,
    trimmedFlux, heightError, bridge_gradient_split]
  by_cases hh : H.value (i₀ l) y ≤ 2 * R
  · obtain ⟨ha, hb⟩ := hk _ _ (hy hw) hh
    simp only [innerAngle, innerBend, blendOne, blendTwo, ha, hb, sub_self, zero_smul,
      neg_zero, Surgery.one_zero, zero_add, one_smul]
    ring
  have hz := height_off H R hR (hy hw) (lt_of_not_ge hh)
  simp only [hz.fderiv_eq, fderiv_zero, Pi.zero_apply, gradientFlux_zero,
    add_zero, mul_zero]
end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
