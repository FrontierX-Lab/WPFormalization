import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCollarTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleGaugeRing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendRing

/-! Moment powers times the transversely cut phase correction. -/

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


variable (S : K.PatchList)

open Physical.Weak.RingFlux

def annularShift (k : ℕ) (i : J₀) (x : V) := K.barrier k i x * K.globalShift S i x

def powerShift (k h : ℕ) (i : J₀) (x : V) :=
  (-K.moment i x) ^ h * K.annularShift S k i x

def truncatedShift (k h : ℕ) (b : ℝ) (i : J₀) (x : V) :=
  (-K.moment i x) ^ h * K.phaseGauge S k b i x

variable {i : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}

theorem truncated_eq (k h : ℕ) {b : ℝ} (hb : 0 < b) (hx : x ∈ K.strip i)
    (hm : K.moment i x < b) :
    Weak.df (K.truncatedShift S k h b i) x = Weak.df (K.powerShift S k h i) x := by
  have he : K.truncatedShift S k h b i =ᶠ[𝓝 x] K.powerShift S k h i := by
    filter_upwards [(K.strip_smooth _ hx).continuousAt.eventually (gt_mem_nhds hm)] with y hy
    rw [truncatedShift, phaseGauge, blendWeight, rise_left hb (le_of_lt hy), sub_zero, one_mul]
    rfl
  rw [Weak.df, Weak.df, he.fderiv_eq]

theorem truncated_off (k h : ℕ) (b : ℝ) (hz : K.blendWeight k b i =ᶠ[𝓝 x] 0) :
    Weak.df (K.truncatedShift S k h b i) x = 0 := by
  have he : K.truncatedShift S k h b i =ᶠ[𝓝 x] 0 := by
    filter_upwards [hz] with y hy
    rw [truncatedShift, phaseGauge, hy, Pi.zero_apply, zero_mul, mul_zero]
  rw [Weak.df, he.fderiv_eq, fderiv_zero, Pi.zero_apply]
  exact ContinuousAlternatingMap.ext fun _ => rfl

def truncatedField (k h : ℕ) (b : ℝ) : TestField (Y₀) (K.collar S) where
  val := K.truncatedShift S k h b
  regular _ _ hx := ((K.strip_smooth _ hx.1).neg.pow h).mul (K.phase_gauge_smooth S k b hx)
  change e y hy hm := by
    rw [truncatedShift, truncatedShift, phaseGauge, phaseGauge,
      K.moment_change e y hy hm.1.1, K.blend_change k b e y hy hm.1.1,
      K.globalShift_change S e hy]

theorem full_turn (k : ℕ) (i : J₀) :
    K.joinedBend S k 2 i = K.innerBend S k i := by
  have he : K.blendWeight k 2 i = K.barrier k i := by
    funext y
    have hm : K.moment i y ≤ 2 := (pairMoment_bounds 0 t.succ (K.projection i y)).2.trans
      (by norm_num)
    rw [blendWeight, rise_left (by norm_num : (0 : ℝ) < 2) hm, sub_zero, one_mul]
  funext y
  rw [joinedBend, innerBend, he]

theorem power_exchange (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    {k j : ℕ} (hj : 2 * shieldSize j ≤ shieldSize k) (δ : ℝ) {b : ℝ}
    (hb : 0 < b) (hx : x ∈ K.collar S i) (h : ℕ) (Q : Alt d₀ 2) :
    let η := Weak.df (K.truncatedShift S k h b i) x
    flux Q 0 η (fderiv ℝ (K.radialTest S j δ (2 * b) i) x) =
      K.barrier j i x * flux Q 0 η (fderiv ℝ (K.radialCut δ i) x) := by
  intro η
  have flux_nil (ζ : V →L[ℝ] ℝ) : flux Q 0 0 ζ = 0 := by
    simpa only [smul_zero, sub_zero, one_mul, sub_self] using flux_sub Q 0 0 0 ζ 1
  by_cases hn : η = 0
  · rw [hn, flux_nil, flux_nil, mul_zero]
  have hz : fderiv ℝ (K.barrier j i) x = 0 := by
    rcases K.nested hx.1.1 hj with h₁ | h₁
    · exact h₁
    exact (hn (K.truncated_off S k h b (by
      filter_upwards [h₁] with y hy
      rw [blendWeight, hy, Pi.zero_apply, mul_zero]))).elim
  have hm : K.moment i x ≤ 2 * b := by
    by_contra! h₂
    refine hn (K.truncated_off S k h b ?_)
    filter_upwards [(K.strip_smooth i hx.1).continuousAt.eventually (lt_mem_nhds h₂)] with y hy
    rw [blendWeight, rise_right hb (le_of_lt hy), sub_self, zero_mul]
    rfl
  have hv : ContDiffAt ℝ 1 (K.radialCut δ i) x :=
    (K.radial_smooth δ hx.1.1.1).of_le (by simp)
  have ha := ((K.dense_barrier hK hT 0).regular j i x hx.1.1).1
  have hh := exchange_rule ((K.collar_open S _).mem_nhds hx) (K.strip_smooth _ hx.1)
    hv ha (rise_smooth (2 * b)) Q Q η (by rw [hz, boundaryFlux, flux_zero])
  simpa only [rise_first (by positivity : 0 < 2 * b) hm, zero_mul, sub_zero, boundaryFlux,
    sub_self, radialTest] using hh

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
