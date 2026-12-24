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

def scaledFactor (r ε δ : ℝ) (l : b₀) (y : V) :=
  ((V₀).normalized S₀ l).realWeight y * localizedMass (Ω₁ (i₀ l) y)
    (r • K.capCurv ε (i₀ l) y) (r • K.capCurv δ (i₀ l) y)

theorem scaled_factor_integrable (r ε δ : ℝ) (l : b₀) :
    Integrable (K.scaledFactor r ε δ l) := by
  have he : K.scaledFactor r ε δ l = fun y =>
      ∑ u : Fin (d₀ + 1), ∑ v : Fin (d₀ + 1),
        radialWeight u v * K.doubleSample ε δ (node u * r) (node v * r) l y := by
    funext y
    simp only [scaledFactor, localizedMass, Finset.mul_sum, doubleSample, smul_smul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [mul_left_comm]
  rw [he]
  exact integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ =>
    ((K.sample_cap ε δ (node u * r) (node v * r)).1 l).const_mul _

def sideSample (r ε δ : ℝ) (l : b₀) (y : V) :=
  ((V₀).normalized S₀ l).realWeight y *
    flux (Ω₁ (i₀ l) y) (r • K.capCurv ε (i₀ l) y) (r • K.outerAngle ε (i₀ l) y)
      (fderiv ℝ (K.radialCut δ (i₀ l)) y)

theorem side_sample_ae (r : ℝ) {ε δ : ℝ} (hd : 0 < δ) (he : 2 * δ ≤ ε) (l : b₀) :
    K.sideSample r ε δ l =ᵐ[volume] fun y =>
      K.radialTail δ (i₀ l) y * K.scaledFactor r ε ε l y - K.scaledFactor r ε δ l y := by
  filter_upwards [section_nonzero_ae hr t (i₀ l)] with y hs
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [sideSample, scaledFactor, hw, zero_mul, mul_zero, sub_zero]
  have hx : y ∈ (Y₀).chart (i₀ l) :=
    ((V₀).normalized S₀ l).inside (((V₀).normalized S₀ l).supported _ hw)
  have hh (q : V →L[ℝ] ℝ) (θ : Alt d₀ 1) :
      r • realModelOneWedge q θ = realModelOneWedge q (r • θ) := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.smul_apply, realModelOneWedge_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [smul_comm r, smul_comm r]
  rw [sideSample, scaledFactor, scaledFactor, radialTail, Set.indicator_of_mem hx,
    K.radial_curvature hd he hx (hs hx), smul_sub, smul_comm r (1 - _), hh, localized_split,
    radial_endpoint]
  ring

theorem side_sample_integrable (r : ℝ) {ε δ : ℝ} (hd : 0 < δ) (he : 2 * δ ≤ ε)
    (l : b₀) : Integrable (K.sideSample r ε δ l) := by
  have hi := K.scaled_factor_integrable r ε ε l
  have hp : Integrable (fun y => K.radialTail δ (i₀ l) y * K.scaledFactor r ε ε l y) := by
    refine hi.norm.mono' ((K.radial_tail_meas δ _).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (K.radial_tail_le δ _ y)
  exact (hp.sub (K.scaled_factor_integrable r ε δ l)).congr (K.side_sample_ae r hd he l).symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
