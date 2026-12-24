import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedOver
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueBranch

/-! Local agreement of an arbitrary continuous lift with the marked analytic branch. -/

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

theorem disk_deck_analytic (g : W₀) {z : ℂ} (hz : z ∈ 𝔻₀) :
    AnalyticAt ℂ (flow.deck g) z := by
  have hh (b : PSL2) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℍ => b • w) := by
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective b
    exact UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp)
  have hd := (diskRead_analytic flow.b.toSL2R⁻¹ _).comp z
    (((hh (flow.r.val.hom g)) _).comp z (diskLift_analytic flow.b.toSL2R hz))
  exact (contMDiffAt_iff_contDiffAt.mp hd).analyticAt

theorem over_branch {z : ℂ} {f b : ℂ → ℂ} {π : ℂ → Surface h (Y₀)}
    (hf : ContinuousAt f z) (hd : f z ∈ upper)
    (he : ∀ᶠ y in 𝓝 z, planeMap flow S (f y) = π y)
    (hb : Surface.Sphere.Lift.Branch 𝔻₀ flow.projection π b z) :
    AnalyticAt ℂ f z ∧ ∃ g : W₀, readPlane flow S ∘ f =ᶠ[𝓝 z] flow.deck g ∘ b := by
  obtain ⟨g,hg⟩ := (flow.projection_eq (b z) (read_inside flow S (f z))).mp
    (hb.2.2.self_of_nhds.trans he.self_of_nhds.symm)
  have ht := (disk_deck_analytic flow g hb.2.1).comp hb.1
  obtain ⟨r,hr,hr'⟩ := flow.projection_inj (read_inside flow S (f z))
  have heq : readPlane flow S ∘ f =ᶠ[𝓝 z] flow.deck g ∘ b := by
    have h₁ := ((read_analytic flow S hd).continuousAt.comp hf).eventually
      (ball_mem_nhds _ hr)
    have h₂ := ht.continuousAt.eventually (ball_mem_nhds _ hr)
    change ∀ᶠ y in 𝓝 z, (flow.deck g ∘ b) y ∈ ball (flow.deck g (b z)) r at h₂
    rw [hg] at h₂
    filter_upwards [he,hb.2.2,h₁,h₂] with y hy hy' hy₁ hy₂
    apply hr' hy₁ hy₂
    rw [show (flow.deck g ∘ b) y = flow.deck g (b y) from rfl,flow.deck_proj]
    exact hy.trans hy'.symm
  refine ⟨?_,g,heq⟩
  have hw := (write_analytic flow S (flow.deck_mem g (b z))).comp (f := flow.deck g ∘ b) ht
  apply hw.congr
  filter_upwards [heq,hf.eventually (upper_open.eventually_mem hd)] with y hy hy'
  exact (congrArg (writePlane flow S) hy.symm).trans (write_read flow S hy')

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
