import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxExchange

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

def physicalMoment : Cₛ where
  val := K.moment
  regular i _ := K.strip_smooth i
  change e y hy hm := K.moment_change e y hy hm.1

def physicalPhase : Pₛ where
  angle := K.connection
  bend := K.bending
  pair i _ := K.strip_pair i
  angle_change := K.strip_fields.1
  bend_change := K.strip_fields.2

def physicalClosed : ClosedField (Y₀) K.strip where
  val := K.N.metrics.curvature 0
  regular i _ hi := scalar_closed hr K.N i hi.1.2
  change e y hy hm := scalar_compatible hr K.N K.height e y hy hm.1

def ringTest (k : ℕ) (f : ℝ → ℝ) (i : J₀) :=
  (K.strip i).indicator fun y => f (K.moment i y) * K.barrier k i y

theorem ring_regular (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hx : x ∈ K.strip i) :
    ContDiffAt ℝ 1 (K.ringTest k f i) x := by
  have hb := (K.shield_regular (shieldSize_bounds k).1
    ((shieldSize_bounds k).2.trans (by norm_num)) i hx.1).1
  refine ((hf.contDiffAt.comp x (K.strip_smooth i hx)).mul hb).congr_of_eventuallyEq ?_
  filter_upwards [(K.strip_open i).eventually_mem hx] with y hy using Set.indicator_of_mem hy _

theorem ring_off (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (k : ℕ) {f : ℝ → ℝ} {r : ℝ} (hr' : 0 < r)
    (hl : ∀ z, z ≤ r → f z = 0) (hu : ∀ z, a / 4 ≤ z → f z = 0)
    (hx : x ∈ (Y₀).chart i) (hn : x ∉ K.strip i) : K.ringTest k f i =ᶠ[𝓝 x] 0 := by
  by_cases hi : x ∈ interior hr i
  · filter_upwards [K.off_strip i hi hn] with y hy
    by_cases hm : y ∈ K.strip i
    · rw [ringTest, Set.indicator_of_mem hm, hu _ hy, zero_mul, Pi.zero_apply]
    exact Set.indicator_of_notMem hm _
  filter_upwards [(K.dense_barrier hK hT 0).support k i x hx hi r hr'] with y hy
  by_cases hm : y ∈ K.strip i
  · rw [ringTest, Set.indicator_of_mem hm, Pi.zero_apply]
    rcases le_or_gt (K.moment i y) r with h | h
    · rw [hl _ h, zero_mul]
    rw [hy hm.1 h, mul_zero]
  exact Set.indicator_of_notMem hm _

theorem ring_speed (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hx : x ∈ K.strip i) (hn : liouville (Ω₁ i x) ≠ 0)
    {u : V} (hQ : ∀ v, (Ω₁ i x) ![u, v] = -fderiv ℝ (K.moment i) x v) :
    fderiv ℝ (K.ringTest k f i) x u = 0 := by
  have hm := (K.strip_smooth i hx).differentiableAt one_ne_zero
  have hb : DifferentiableAt ℝ (K.barrier k i) x :=
    ((K.shield_regular (shieldSize_bounds k).1
      ((shieldSize_bounds k).2.trans (by norm_num)) i hx.1).1).differentiableAt one_ne_zero
  have hs := (hf.differentiable one_ne_zero (K.moment i x)).hasDerivAt
  have h := (hs.comp_hasFDerivAt x hm.hasFDerivAt).mul hb.hasFDerivAt
  have he : K.ringTest k f i =ᶠ[𝓝 x] (f ∘ K.moment i) * K.barrier k i := by
    filter_upwards [(K.strip_open i).eventually_mem hx] with y hy using Set.indicator_of_mem hy _
  have hz : fderiv ℝ (K.moment i) x u = 0 := by
    have h' := swap_pair (Ω₁ i x) u u
    rw [hQ] at h'
    linarith
  rw [he.fderiv_eq, h.fderiv]
  simp [K.shield_direction hx hn hQ k, hz]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
