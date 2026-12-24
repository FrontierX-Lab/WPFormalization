import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendLevels
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSectionVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularCoefficient

/-! Read the measured volume deficit on the same open collar for every level. -/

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

def readsMass {d m : ℕ} (F : ℕ → Fin m → RealModel d → ℝ) (v : ℝ) : Prop :=
  (∀ k l, Integrable (F k l)) ∧ Tendsto (fun k => ∑ l, ∫ y, F k l y) atTop (𝓝 v)

def monitor (f : ℝ → ℝ) (G : Alt d₀ 2 → Alt d₀ 2 → Alt d₀ 1 → (V →L[ℝ] ℝ) → ℝ)
    (k : ℕ) (l : C) (y : V) : ℝ :=
  let i := (W₁).chart l
  let m := K.moment i
  let T := K.bending i y
  f (m y) * (interior hr i).indicator (fun x =>
    (W₁).weight l x * K.barrier k i x *
      G ((Q₁) i x - m x • T) T (K.connection i x) (fderiv ℝ m x)) y

def deficit (hp : 2 < 2 * g + n) (t : Fin n) (b : ℝ) :=
  capVolume hp t 0 0 - ((actualWPStableMeasure g (n + 1) (stable_succ hp) 0
    (fun _ => le_rfl)) {x | b ≤ pairMoment 0 t.succ x}).toReal

def sweep (f : ℝ → ℝ) (b : ℝ) :=
  K.monitor f (fun Q T θ ξ => flux Q (b • T) (b • θ) ξ)

set_option maxHeartbeats 1100000 in
-- Compare the frozen and the physical flux on the support of the test.
theorem sweep_density {f : ℝ → ℝ} (hs : OnStrip (a / 4) f) (k : ℕ) (l : C) (y : V) :
    K.sweep f a k l y = a * (f (K.momentAt l y) * K.densityAt k l y) := by
  obtain ⟨u,v,_,hv,hf⟩ := hs
  by_cases hm : K.momentAt l y ∈ Set.Ioo u v
  · unfold sweep monitor densityAt sectionMass stripWeight
    dsimp only
    by_cases hi : y ∈ interior hr ((W₁).chart l)
    · have hy : y ∈ K.strip ((W₁).chart l) :=
        ⟨hi,lt_trans hm.2 (by linarith [K.positive])⟩
      rw [Set.indicator_of_mem hi, Set.indicator_of_mem hy]
      unfold atLevel frozen momentAt
      rw [self_flux,flux_angle_smul]
      ring
    have hy : y ∉ K.strip ((W₁).chart l) := fun h => hi h.1
    rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem hy,mul_zero,mul_zero,mul_zero]
  have h := hf _ hm
  unfold sweep monitor
  dsimp only
  unfold momentAt at h ⊢
  rw [h,zero_mul,zero_mul,mul_zero]

set_option maxHeartbeats 1300000 in
-- Apply the strip theorem before passing to the exhaustion of the open part.
theorem sweep_mass (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : OnStrip (a / 4) f) :
    readsMass (K.sweep f a) ((∫ t, f t) * deficit hr t a) := by
  have hp : 0 < a / 4 := by have := K.positive; positivity
  have h (k : ℕ) := (K.constant_density hK hT k).strip_integral
    (fun _ => K.moment_measurable _) hp hf hs
  refine ⟨fun k l => ?_,?_⟩
  · rw [funext (K.sweep_density hs k l)]
    exact ((h k).1 l).const_mul a
  refine ((K.section_volume hK hT).const_mul (∫ t, f t)).congr' ?_
  filter_upwards with k
  simp_rw [K.sweep_density hs,integral_const_mul]
  rw [← Finset.mul_sum,(h k).2,mul_left_comm]
  rfl

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
