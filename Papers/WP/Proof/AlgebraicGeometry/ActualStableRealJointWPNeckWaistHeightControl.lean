import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightError
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleEdgeLimit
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

def heightControl (δ : ℝ) (l : b₀) :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ ((V₀).piece l).realSupport, y ∈ interior hr (i₀ l) →
    fderiv ℝ (K.radialCut δ (i₀ l)) y ≠ 0 →
      let i := i₀ l
      let v := a - K.moment i y
      let T := heightEnergy K.N i (H.value i) y
      Controlled T R (v • K.unitBend S i y) ∧
        Controlled T R (realModelOneWedge (fderiv ℝ (K.radialCut δ i) y)
          (v • K.unitAngle S i y))

theorem heightError_bound (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H) (ε : ℝ)
    {δ : ℝ} (hd : 0 < δ) (l : b₀) (hc : K.heightControl H S δ l) :
    ∃ b : V → ℝ, Integrable b ∧ ∀ᶠ R in atTop,
      ∀ᵐ y, ‖K.heightError H S R ε δ l y‖ ≤ b y := by
  obtain ⟨C, hC, hQ⟩ := K.height_chart ε hd l
  obtain ⟨D, hD, ht⟩ := hc
  obtain ⟨b, hi, hp, hh⟩ := hb l (2 + C ^ 2 + C + D) (by positivity)
  obtain ⟨L, hL⟩ := ((V₀).piece l).compactReal.exists_bound_of_continuousOn
    ((V₀).normalized S₀ l).smoothReal.continuous.continuousOn
  refine ⟨_, (hi.add hi).const_mul |L|, ?_⟩
  filter_upwards [K.height_radial H hN] with R hR
  filter_upwards [small_full hr l] with y hy
  have hp' : 0 ≤ |L| * (b y + b y) :=
    mul_nonneg (abs_nonneg _) (add_nonneg (hp _) (hp _))
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simpa only [heightError, hw, zero_mul, norm_zero, Pi.add_apply] using hp'
  by_cases hq : fderiv ℝ (K.radialCut δ (i₀ l)) y = 0
  · simpa only [heightError, gradientFlux, hq, flux_zero, sub_zero, mul_zero, norm_zero,
      Pi.add_apply] using hp'
  have hs : y ∈ ((V₀).piece l).realSupport := ((V₀).normalized S₀ l).supportReal hw
  obtain ⟨hB, hβ⟩ := hQ y hs hq
  obtain ⟨hT, hθ⟩ := ht y hs (hy hw) hq
  have he := heightEnergy_control (hy hw).2 (hN.1 _ _ (hy hw).2) (H.value (i₀ l))
  obtain ⟨hu, hv⟩ := height_bound (hr := hr) H R (i₀ l) y
  rw [heightError, norm_mul]
  refine mul_le_mul ((hL _ hs).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
  exact gradient_majorize hD hC he.1 he.2.2 hT hθ hB hβ (hR _ _ (hy hw))
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hu]) (hh _ ⟨hs, (hy hw).2⟩)
end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
