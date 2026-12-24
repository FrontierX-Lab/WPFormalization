import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeLevelKernel

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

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

def densityAt (k : ℕ) :=
  sectionMass (W₁) K.strip K.moment (K.barrier k) (Q₁) (K.atLevel a)
    K.bending K.connection

def momentAt (l : Fin (finite hr).choose) := K.moment ((W₁).chart l)

set_option maxHeartbeats 950000 in
-- The same angular form is used to freeze both of the limiting two-forms.
theorem constant_density (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (k : ℕ) : NullDerivative (a / 4) K.momentAt (K.densityAt k) := by
  have hc := K.dense_barrier hK hT 0
  refine horizontal_push (Y₀) (W₁) (FiniteCover.exchange S₀ V₀ V₀)
    K.strip K.strip_change (K.atLevel 0) K.connection (K.atLevel a) K.bending K.strip_open
    (fun i _ => K.level_kernel 0 a i) (fun i _ => K.level_pair 0 i) (fun i _ => K.level_pair a i)
    (fun i _ => K.strip_pair i) (K.level_compatible 0) K.strip_fields.1 (K.level_compatible a)
    K.moment (K.barrier k) (fun i _ => K.strip_smooth i)
    (fun i x hx => (hc.regular k i x hx.1).1) ?_
    (hc.strip (fun _ _ hy => hy.1) (fun i _ => K.off_strip i) k)
    (fun e x hx h => ⟨hc.invariant k e x hx h.1,K.moment_change e x hx h.1⟩)
  intro i x hx
  have h := hc.inner_flux k 0 i x hx hx.1
    (scalar_closed hr K.N i hx.1.2) ((K.primitive_pair 0).2.2 i x hx.1)
    (K.strip_pair i hx) (K.strip_smooth i hx)
  rw [K.strip_frozen 0 i hx] at h
  exact h

theorem fixed_density (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (hs : OnStrip (a / 4) f) (hu : (∫ t, f t) = 1) :
    (∀ l, Integrable (fun y => f (K.momentAt l y) * K.densityAt k l y)) ∧
    a * (∑ l, ∫ y, f (K.momentAt l y) * K.densityAt k l y) = K.sectionIntegral k := by
  obtain ⟨hi,he⟩ := (K.constant_density hK hT k).strip_test (fun _ => K.moment_measurable _)
    (by have := K.positive; positivity) hf hs hu
  exact ⟨hi,congrArg (a * ·) he⟩

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
