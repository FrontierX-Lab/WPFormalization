import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedGreenJump

/-! Green's formula for a compactly tested one-form crossing a single wall. -/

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

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
open Drop.PuncturedStokes
namespace Half

local notation "p" => Complex.measurableEquivRealProd.symm
set_option quotPrecheck false
local notation "Ω" => {z : ℂ | 0 < z.re}


open Plane Physical.Liouville.Puncture

local notation "One" => ℂ → ℂ →L[ℝ] ℝ

variable {w : ℂ → ℝ} (hw : Test w) {b l r : ℂ → ℂ →L[ℝ] ℝ}
    (hl : ∀ z ∈ tsupport w, ContDiffAt ℝ ∞ l z)
    (hr : ∀ z ∈ tsupport w, ContDiffAt ℝ ∞ r z)
    (hs : ∀ z ∈ tsupport w, z.re ≠ 0 → ContDiffAt ℝ ∞ b z)
    (he : ∀ z ∈ tsupport w, z.re = 0 →
      ∀ᶠ y in 𝓝 z, b y = if 0 < y.re then r y else l y)


include hw hl hr hs he in
theorem jump_dir (u v : ℂ) :
    Integrable (dir u (fun z => w z * b z v)) ∧
      (∫ z, dir u (fun x => w x * b x v) z) =
        ∫ z in Ω, dir u (fun x => w x * (r x v - l x v)) z := by
  let F (z : ℂ) := w z * b z v
  let H (z : ℂ) := w z * (r z v - l z v)
  have ht : ContDiff ℝ ∞ H := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport w
    · exact hw.smooth.contDiffAt.mul (((hr z hz).clm_apply contDiffAt_const).sub
        ((hl z hz).clm_apply contDiffAt_const))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with t ht
    simp only [H,ht,Pi.zero_apply,zero_mul]
  apply jumped_partial (f := F) (g := H)
    (hw.compact.mul_right (f' := fun z => b z v))
    (hw.compact.mul_right (f' := fun z => r z v - l z v)) ht
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport w
  · by_cases ht' : z.re = 0
    · apply (hw.smooth.contDiffAt.mul
        ((hl z hz).clm_apply (contDiffAt_const (c := v)))).congr_of_eventuallyEq
      filter_upwards [he z hz ht'] with y hy
      by_cases h : 0 < y.re
      · rw [Pi.sub_apply, indicator_of_mem (show y ∈ Ω from h)]
        simp only [F,H,hy,h,ite_true]
        ring
      rw [Pi.sub_apply, indicator_of_notMem (show y ∉ Ω from h)]
      simp [F,hy,h]
    apply (hw.smooth.contDiffAt.mul ((hs z hz ht').clm_apply
      (contDiffAt_const (c := v)))).sub
    rcases indicator_germ (f := H) ht' with ⟨h,_⟩|⟨h,_⟩
    · exact ht.contDiffAt.congr_of_eventuallyEq h
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with t ht
  simp [F,H,ht,indicator_apply]

include hw hs in
theorem local_product (v u z : ℂ) (hz : z.re ≠ 0) :
    dir v (w * (fun y => b y u)) z =
      dir v w z * b z u + w z * dir v (fun y => b y u) z := by
  by_cases hh : z ∈ tsupport w
  · have hh' : ContDiffAt ℝ ∞ (fun y => b y u) z :=
      (hs z hh hz).clm_apply contDiffAt_const
    have hf := (hw.smooth.differentiable (by simp) z).hasFDerivAt
    have hg := (hh'.differentiableAt (by simp)).hasFDerivAt
    simp [dir, (hf.mul hg).fderiv, mul_comm, add_comm]
  have h := notMem_tsupport_iff_eventuallyEq.mp hh
  have hh' : w * (fun y => b y u) =ᶠ[𝓝 z] 0 := by
    filter_upwards [h] with t ht
    simp [ht]
  simp [dir, hh'.fderiv_eq, h.fderiv_eq, h.self_of_nhds]

end Half
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
