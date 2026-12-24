import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightMask
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleEdgeLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistSideField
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

variable (H : Height (stable_succ hr)) (S : K.PatchList)
local notation "PF" => AngleField (Y₀) (K.collar S)

theorem height_mask_all (R ε : ℝ) (hR : 0 < R) :
    ∀ᶠ j in atTop, ∀ δ, ∀ l : b₀,
      (fun y => K.barrier j (i₀ l) y * K.comparisonFlux S (K.collarHeightCap H R ε S) δ l y)
      =ᵐ[volume] K.heightMass H R ε δ l := by
  filter_upwards [K.barrier_plateau H (2 * R)] with j hj δ l
  simp only [K.comparison_height]
  filter_upwards [small_full hr l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [heightMass, hw, zero_mul, mul_zero]
  by_cases hh : H.value (i₀ l) y ≤ 2 * R
  · rw [(hj _ _ (hy hw) hh).1, one_mul]
  have hz := (height_off H R hR (hy hw) (lt_of_not_ge hh)).self_of_nhds
  rw [heightMass, K.height_flux, flux_angle_smul, hz]
  simp only [Pi.zero_apply, zero_mul, mul_zero]

theorem height_success {s : ℝ} (hs : 0 < s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℕ → ℕ) (r : ℕ → ℝ), Tendsto r atTop atTop →
      (∀ v, 0 < r v) → ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
        (∀ v, 2 * shieldSize (j v) ≤ shieldSize (k v)) ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          K.successfulComparison S (fun v => K.collarHeightCap H (r v) ε S) j s ε δ := by
  obtain ⟨ε, he, hu⟩ := K.cap_away hs
  refine ⟨ε, he, fun k r ht hp => ?_⟩
  have ht' : Tendsto (fun j => 2 * shieldSize j) atTop (𝓝 0) := by
    simpa using shieldSize_limit.const_mul 2
  have hj (v : ℕ) := (((eventually_ge_atTop v).and
    (ht'.eventually (gt_mem_nhds (shieldSize_bounds (k v)).1))).and
      ((K.clear_height_cap H (r v) ε S hu (hp v)).and
        (K.height_mask_all H S (r v) ε (hp v)))).exists
  choose j hj using hj
  refine ⟨j, tendsto_atTop_mono (f := id) (fun v => (hj v).1.1) tendsto_id,
    fun v => (hj v).1.2.le, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos he))] with δ hd hδ
  change δ < ε / 2 at hδ
  change 0 < δ at hd
  have hh : 2 * δ ≤ ε := by linarith
  refine ⟨Eventually.of_forall fun v => ⟨(hj v).2.1, fun l => ?_⟩,
    (K.height_integral_limit H hd hh).comp ht⟩
  exact ⟨(K.height_mass_limit H hd hh l).1 _, (hj v).2.2 δ l⟩
end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
