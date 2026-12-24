import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleEdgeLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightMeas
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

theorem trimmed_balance {R : ℝ} (hR : 0 < R) (ε δ : ℝ) {k : ℕ}
    (hk : K.heightZone H R k) (j : ℕ)
    (hi : ∀ l, Integrable fun y => K.barrier j (i₀ l) y *
      K.endpointFlux S (K.collarHeightCap H R ε S) k δ l y)
    (he : ∀ l, Integrable fun y => K.barrier j (i₀ l) y * K.heightError H S R ε δ l y) :
    K.trimmedTotal H S R ε δ k j =
      K.endpointTotal S (K.collarHeightCap H R ε S) k j δ - K.gradientTotal H S R ε δ j := by
  unfold trimmedTotal endpointTotal gradientTotal
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_sub (hi l) (he l)]
  refine integral_congr_ae ?_
  filter_upwards [K.height_error_split H S hR ε δ hk l] with y hy
  rw [hy, Pi.add_apply, mul_add, add_sub_cancel_right]

theorem trimmed_limit (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    (hc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ l, K.heightControl H S δ l) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℕ → ℝ, Tendsto r atTop atTop → (∀ v, 0 < r v) →
      ∃ k j : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto j atTop atTop ∧
        (∀ v, K.heightZone H (r v) (k v)) ∧
        (∀ v, 2 * shieldSize (j v) ≤ shieldSize (k v)) ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), Tendsto
          (fun v => K.trimmedTotal H S (r v) ε δ (k v) (j v)) atTop
            (𝓝 (capVolume hr t 0 0 - ((ν₁) {z | a ≤ pairMoment 0 t.succ z}).toReal -
              K.compactIntegral ε δ)) := by
  obtain ⟨s, hs, hL⟩ := K.endpoint_mass S hK hT hS
  obtain ⟨ε, he, hu⟩ := K.height_success H S hs
  refine ⟨ε, he, fun r ht hp => ?_⟩
  obtain ⟨k, hk, hZ⟩ := K.height_zone_sequence H r
  obtain ⟨j, hj, hj', hJ⟩ := hu k r ht hp
  refine ⟨k, j, hk, hj, hZ, hj', ?_⟩
  filter_upwards [hL, hJ, K.active_band S hS, hc, self_mem_nhdsWithin]
    with δ hδ hq ha he' hd
  obtain ⟨hG, hG'⟩ := K.heightError_limit H S ht j hN hb ε hd ha he'
  have h := (((K.section_volume hK hT).comp hj).sub hq.2).sub hG'
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hG, hq.1] with v hv hv'
  obtain ⟨hi, hf⟩ := hδ _ _ _ (hj' v) hv'.1 hv'.2
  rw [K.trimmed_balance H S (hp v) ε δ (hZ v) (j v) hi hv, hf]
  rfl
end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
