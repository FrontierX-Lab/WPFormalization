import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedLine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueForm

/-! The boundary correction for two smooth scalar primitives equals their additive jump. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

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
namespace Weighted

variable {G : Type} [Group G] {D : Set ℂ} {δ : G → ℂ → ℂ}


open Pieces.Moving Plane Physical.Liouville.Puncture

variable (h : Action D δ) {w : ℂ → ℝ} (hw : Weight D δ w)

variable {T : ℝ} (ht : 0 < T) (a : G)
    (ha : ∀ i : ℤ, ∀ t : ℝ, δ (a ^ i) (line t) = line (t + i • T))
    (hm : ∀ t, line t ∈ D)
    (hp : ∀ g t, δ g (line t) ∈ tsupport w → ∃ i : ℤ, a ^ i = g)


include h hw ht ha hm hp in
theorem line_period (hi : ∀ z ∈ D, 0 < z.im) {f g : ℂ → ℝ}
    (hf : ∀ z ∈ D, ContDiffAt ℝ ∞ f z)
    (hg : ∀ z ∈ D, ContDiffAt ℝ ∞ g z) (F H : ℂ → Mat) {c : ℝ}
    (he : ∀ t, f (δ a (line t)) - g (δ a (line t)) = f (line t) - g (line t) + c) :
    (∫ t : ℝ, w (t * Complex.I) *
      (traceForm F H g (t * Complex.I) Complex.I - traceForm F H f (t * Complex.I) Complex.I)) =
        c := by
  let u := f - g
  let v := fun t => fderiv ℝ u (line t) (line t)
  have hu (t : ℝ) : ContDiffAt ℝ ∞ u (line t) :=
    (hf _ (hm t)).sub (hg _ (hm t))
  have hv (t : ℝ) : HasDerivAt (u ∘ line) (v t) t :=
    ((hu t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (line_deriv t)
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun t =>
    ((show ContDiffAt ℝ ∞ (fderiv ℝ u) (line t) from (hu t).fderiv_right (by
      simp)).continuousAt.comp line_cont.continuousAt).clm_apply
      line_cont.continuousAt
  have hq (t : ℝ) : (u ∘ line) (t + T) = (u ∘ line) t + c := by
    have hq' : δ a (line t) = line (t + T) := by simpa using ha 1 t
    simpa only [hq',u,comp_apply,Pi.sub_apply] using he t
  obtain ⟨S,hS⟩ := line_sums h hw ht a ha hm hp
  have hval := period_value ht hv hc hq (hw.smooth.continuous.comp line_cont)
    (line_compact hw hi) S hS
  let A := fun t : ℝ => w (t * Complex.I) *
    (traceForm F H g (t * Complex.I) Complex.I - traceForm F H f (t * Complex.I) Complex.I)
  have hz (t : ℝ) (ht : t ∉ Ioi (0 : ℝ)) : A t = 0 := by
    have hh : (t : ℂ) * Complex.I ∉ tsupport w := fun h' =>
      ht (by simpa using hi _ (hw.inside h'))
    simp [A,(notMem_tsupport_iff_eventuallyEq.mp hh).self_of_nhds]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← integral_comp_exp]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) hval
  change Real.exp t • (w (line t) * (traceForm F H g (line t) Complex.I -
    traceForm F H f (line t) Complex.I)) = w (line t) * fderiv ℝ (f - g) (line t) (line t)
  have hv' : line t = Real.exp t • Complex.I := by rw [Complex.real_smul]; rfl
  rw [fderiv_sub ((hf _ (hm t)).differentiableAt (by simp))
    ((hg _ (hm t)).differentiableAt (by simp)),sub_apply,
    traceForm_eval,traceForm_eval,hv',map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

end Weighted
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
