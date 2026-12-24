import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedRead

/-! The literal closed-fibre trace paired with an arbitrary actual marked cut. -/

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


variable (u v : RealModel (WP.dimension g 0)) (F H : ℂ → Mat)
  (hF : ContDiffOn ℝ ∞ F (ball (0 : ℂ) 1))
  (hH : ContDiffOn ℝ ∞ H (ball (0 : ℂ) 1))
  (hU : ∀ d : Deck (actualWPReference g 0 h).val, ∀ z ∈ ball (0 : ℂ) 1,
    F (flow.deck d z) = velocity flow.regular u d + act ((flow.f x).val.hom d) (F z))
  (hV : ∀ d : Deck (actualWPReference g 0 h).val, ∀ z ∈ ball (0 : ℂ) 1,
    H (flow.deck d z) = velocity flow.regular v d + act ((flow.f x).val.hom d) (H z))


variable (hx : complexify (WP.dimension g 0) x ∈ (domains h i).coordinates.domain)
    (T : Forget.Fibre.System (Drop.forget h)
      ((domains h).curve i (complexify (WP.dimension g 0) x)))

local notation "c₀" => complexify d₀
local notation "J₀" => Hermitian.J d₀
local notation "Λ" k:max => Drop.leafLog (Drop.markedMetric h) hx T k
local notation "ι₀" => Fin (WP.dimension g 0)
local notation "Wedge" k:max z:max =>
  traceWedge (deformation J₀ (Λ k) (c₀ u) (c₀ x,z)) (deformation J₀ (Λ k) (c₀ v) (c₀ x,z))

set_option maxHeartbeats 1700000 in
-- Match continuous lifts with the standard branch on each chart and apply the closed-plane flux.
include hF hH hU hV in
theorem native_surface
    (hb : ∀ k z, z ∈ ball (0 : ℂ) (T.disk k).small.r →
      ∃ b, Surface.Sphere.Lift.Branch 𝔻₀ flow.projection (parametrization h (T.disk k)) b z ∧
        traceWedge (fderiv ℝ (F ∘ b) z) (fderiv ℝ (H ∘ b) z) = Wedge k z)
    {j : ι₀} (A : Cut (D₀) j) (hp : ∀ b ∈ ends A, Peripheral (P₀) b) (he : ends A = []) :
    Drop.Genus.nativeTrace hx T (c₀ u) (c₀ v) = -surfaceFunctional flow.regular A hp v u := by
  obtain ⟨a,haxis,ha,⟨S⟩⟩ := flow_axis flow j
  obtain ⟨w,hw,hz⟩ := waist_test S ha (planeMap flow S) (over_open flow S)
    (over_onto flow S) (over_orbit flow S)
  let Φ := F ∘ readPlane flow S
  let Ψ := H ∘ readPlane flow S
  let K := fun z => traceWedge (fderiv ℝ Φ z) (fderiv ℝ Ψ z)
  have h₁ : Drop.Genus.nativeTrace hx T (c₀ u) (c₀ v) = ∫ z, w z * K z := by
    apply atlas_compare T (moving S) hw (planeMap flow S) (over_orbit flow S)
      (free_move flow S) (fun k z => Wedge k z)
      (fun k => Drop.Genus.fibre_integrable_trace hx T k (c₀ u) (c₀ v)) K (over_disk flow S T)
    intro k z h₀ l hl hl' hm
    obtain ⟨b,hb,hb'⟩ := hb k z h₀
    rw [← hb']
    exact read_trace flow S u v F H hF hH hU hV hl hl' hm hb
  rw [h₁,closed_surface flow.regular A hp he u v]
  apply trace_total (flow.f x) (velocity flow.regular u) (velocity flow.regular v)
    (flowEquiv flow).symm S ha hw hz Φ Ψ (read_smooth flow S F hF) (read_smooth flow S H hH)
    _ _ (velocity_cocycle _ _) (velocity_cocycle _ _) A he
    (markedImagePeripheral (completeMarking flow.r)) haxis flow.F flow.orientation flow.base
  · intro d z _
    simp only [Φ,comp_apply,read_move,hU _ _ (read_inside flow S z)]
  intro d z _
  simp only [Ψ,comp_apply,read_move,hV _ _ (read_inside flow S z)]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
