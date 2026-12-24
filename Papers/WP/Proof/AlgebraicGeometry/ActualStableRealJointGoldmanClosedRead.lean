import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedBranch

/-! The Jacobian formula for the marked trace is independent of the choice of local lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function
open Physical Physical.SmoothCurves Physical.Boundary
open Forget.Fibre Surface Weighted Filling Developing
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Stage1 WP.V5.Spectral.FilledWeightCocycle
open scoped Manifold

open Surface.Path
variable {g : ℕ} {h : 2 < 2 * g + 0}
    {i : Index (families h)} {x : RealModel (WP.dimension g 0)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g 0) x)).prestable.projection]
    (flow : Surface.Path.MarkedFlow h i x)

local notation "d₀" => WP.dimension g 0
local notation "V₀" => RealModel d₀
local notation "Y₀" => Pieces.curve (domains h) i (complexify d₀ x)
local notation "P₀" => actualWPPeripheral g 0 h
local notation "R₀" => actualWPReference g 0 h
local notation "D₀" => actualWPPants g 0 h
local notation "W₀" => Deck (Subtype.val (R₀))
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0


variable {a : PSLAxis (flowImage flow).val} (S : CutSides a)

local notation "𝕄" => (flowEquiv flow)
local notation "Γ₀" => Subtype.val (flowImage flow)

variable (u v : RealModel (WP.dimension g 0)) (F H : ℂ → Mat)
  (hF : ContDiffOn ℝ ∞ F (ball (0 : ℂ) 1))
  (hH : ContDiffOn ℝ ∞ H (ball (0 : ℂ) 1))
  (hU : ∀ d : Deck (actualWPReference g 0 h).val, ∀ z ∈ ball (0 : ℂ) 1,
    F (flow.deck d z) = velocity flow.regular u d + act ((flow.f x).val.hom d) (F z))
  (hV : ∀ d : Deck (actualWPReference g 0 h).val, ∀ z ∈ ball (0 : ℂ) 1,
    H (flow.deck d z) = velocity flow.regular v d + act ((flow.f x).val.hom d) (H z))

local notation "F₀" => F ∘ (readPlane flow S)
local notation "H₀" => H ∘ (readPlane flow S)

theorem read_smooth (hF : ContDiffOn ℝ ∞ F 𝔻₀) (z : ℂ) (hz : z ∈ upper) :
    ContDiffAt ℝ ∞ (F₀) z :=
  (hF.contDiffAt (isOpen_ball.mem_nhds (read_inside flow S z))).comp z
    ((read_analytic flow S hz).contDiffAt.restrict_scalars ℝ)

theorem read_derivative (hF : ContDiffOn ℝ ∞ F 𝔻₀)
    (u : V₀) (hU : ∀ d : W₀, ∀ z ∈ 𝔻₀,
      F (flow.deck d z) = velocity flow.regular u d + act ((flow.f x).val.hom d) (F z))
    {z : ℂ} {f b : ℂ → ℂ} (hb : AnalyticAt ℂ b z) (hm : b z ∈ 𝔻₀)
    (d : W₀) (he : readPlane flow S ∘ f =ᶠ[𝓝 z] flow.deck d ∘ b) (t : ℂ) :
    fderiv ℝ ((F₀) ∘ f) z t = act ((flow.f x).val.hom d) (fderiv ℝ (F ∘ b) z t) := by
  have hh : DifferentiableAt ℝ (F ∘ b) z :=
    ((hF.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt (by simp)).comp z
      (hb.differentiableAt.restrictScalars ℝ)
  let A := (act ((flow.f x).val.hom d)).toContinuousLinearMap
  have hh' : HasFDerivAt ((F₀) ∘ f) (A.comp (fderiv ℝ (F ∘ b) z)) z := by
    apply ((A.hasFDerivAt.comp z hh.hasFDerivAt).const_add
      (velocity flow.regular u d)).congr_of_eventuallyEq
    filter_upwards [he,hb.continuousAt.eventually (isOpen_ball.eventually_mem hm)] with y hy hy'
    exact (congrArg F hy).trans (hU _ _ hy')
  rw [hh'.fderiv]
  rfl

set_option maxHeartbeats 710000 in
-- The two conjugated Jacobians cancel by invariance of the trace pairing.
include hF hH hU hV in
theorem read_trace {z : ℂ} {f b : ℂ → ℂ} {π : ℂ → Surface h (Y₀)}
    (hf : ContinuousAt f z) (hd : f z ∈ upper)
    (he : ∀ᶠ y in 𝓝 z, planeMap flow S (f y) = π y)
    (hb : Surface.Sphere.Lift.Branch 𝔻₀ flow.projection π b z) :
    DifferentiableAt ℝ f z ∧
      |(fderiv ℝ f z).det| * traceWedge (fderiv ℝ (F₀) (f z)) (fderiv ℝ (H₀) (f z)) =
        traceWedge (fderiv ℝ (F ∘ b) z) (fderiv ℝ (H ∘ b) z) := by
  obtain ⟨ha,d,heq⟩ := over_branch flow S hf hd he hb
  refine ⟨ha.differentiableAt.restrictScalars ℝ,?_⟩
  rw [← Drop.trace_affine_comp ha ((read_smooth flow S F hF _ hd).differentiableAt (by simp))
    ((read_smooth flow S H hH _ hd).differentiableAt (by simp))]
  simp only [traceWedge,read_derivative flow S F hF u hU hb.1 hb.2.1 d heq,
    read_derivative flow S H hH v hV hb.1 hb.2.1 d heq,trace_act]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
