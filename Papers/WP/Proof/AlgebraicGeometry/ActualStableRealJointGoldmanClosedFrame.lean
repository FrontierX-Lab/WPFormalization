import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueChange

/-! Area density and equivariance of a family of corrected trace forms. -/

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

open Metric Function

open Pieces.Moving Plane Physical.Liouville.Puncture Weighted

variable {D : Set ℂ} {F H : ℂ → Mat}
    (hF : ∀ z ∈ D, ContDiffAt ℝ ∞ F z)
    (hH : ∀ z ∈ D, ContDiffAt ℝ ∞ H z)


theorem trace_continuous {z : ℂ} (hf : ContDiffAt ℝ ∞ F z) (hh : ContDiffAt ℝ ∞ H z) :
    ContinuousAt (fun u => traceWedge (fderiv ℝ F u) (fderiv ℝ H u)) z := by
  have hc {f : ℂ → Mat} (h : ContDiffAt ℝ ∞ f z) (v : ℂ) :
      ContinuousAt (fun y => fderiv ℝ f y v) z :=
    (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).continuousAt.clm_apply continuousAt_const
  exact ((dot.continuous.continuousAt.comp (hc hf 1)).clm_apply (hc hh Complex.I)).sub
    ((dot.continuous.continuousAt.comp (hc hf Complex.I)).clm_apply (hc hh 1))

theorem weighted_integrable {G : Type} {δ : G → ℂ → ℂ} {w : ℂ → ℝ} (hw : Weight D δ w)
    {f : ℂ → ℝ} (hc : ∀ z ∈ D, ContinuousAt f z) : Integrable (fun z => w z * f z) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hw.compact.mul_right
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport w
  · exact hw.smooth.continuous.continuousAt.mul (hc _ (hw.inside hz))
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
  simp only [hy,Pi.zero_apply,zero_mul]

theorem trace_curl_of_local {z : ℂ} (hf : ContDiffAt ℝ ∞ F z)
    (hh : ContDiffAt ℝ ∞ H z) {u : ℂ → ℝ} (hu : ContDiffAt ℝ ∞ u z)
    {B : ℂ → ℂ →L[ℝ] ℝ} (he : B =ᶠ[𝓝 z] traceForm F H u) :
    curl B z = traceWedge (fderiv ℝ F z) (fderiv ℝ H z) := by
  have hv (a : ℂ) : (fun y => B y a) =ᶠ[𝓝 z] fun y => traceForm F H u y a := by
    filter_upwards [he] with y hy using congrArg (fun L : ℂ →L[ℝ] ℝ => L a) hy
  rw [← traceForm_curl hf hh hu,curl,curl,dir,dir,dir,dir,
    (hv Complex.I).fderiv_eq,(hv 1).fderiv_eq]

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
    (U V : Deck R.val → Mat)

include hH in
theorem pull_frame {δ : ℂ → ℂ} {f g : ℂ → ℝ} {z : ℂ}
    (ho : IsOpen D) (hz : z ∈ D) (hd : δ z ∈ D)
    (hδ : DifferentiableAt ℝ δ z)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g (δ z))
    (a : Deck R.val) (r : ℝ)
    (h₁ : F (δ z) = U a + act (ρ.val.hom a) (F z))
    (h₂ : ∀ y ∈ D, H (δ y) = V a + act (ρ.val.hom a) (H y))
    (h₃ : ∀ y ∈ D, g (δ y) = trace (U a) (act (ρ.val.hom a) (H y)) - r + f y) :
    traceForm F H f z = (traceForm F H g (δ z)).comp (fderiv ℝ δ z) := by
  have he : traceForm (F ∘ δ) (H ∘ δ) (g ∘ δ) z = traceForm F H f z := by
    apply form_change (a := a) (U := U) (W := V) (ρ := ρ) (z := fun _ => r)
    · exact (hH z hz).differentiableAt (by simp)
    · exact hf.differentiableAt (by simp)
    · exact h₁
    · filter_upwards [ho.mem_nhds hz] with y hy using h₂ y hy
    filter_upwards [ho.mem_nhds hz] with y hy using h₃ y hy
  rw [← he]
  ext v
  rw [ContinuousLinearMap.comp_apply,traceForm_eval,traceForm_eval,
    fderiv_comp _ ((hH _ hd).differentiableAt (by simp)) hδ,
    fderiv_comp _ (hg.differentiableAt (by simp)) hδ]
  rfl

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
