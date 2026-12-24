import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedGreenDir

/-! The entire weighted boundary flux equals the jump along the designated wall. -/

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
theorem green (hi : Integrable (fun z => w z * curl b z)) :
    Integrable (exterior w b) ∧
      (∫ z, w z * curl b z) = - (∫ z, exterior w b z) -
        ∫ t : ℝ, w (t * Complex.I) * (r (t * Complex.I) Complex.I - l (t * Complex.I) Complex.I)
          := by
  let F (v : ℂ) := w * (fun z => b z v)
  let H (v : ℂ) := w * (fun z => r z v - l z v)
  have hk (v) : HasCompactSupport (H v) :=
    hw.compact.mul_right (f' := fun z => r z v - l z v)
  have hd (v) : ContDiff ℝ ∞ (H v) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport w
    · exact hw.smooth.contDiffAt.mul (((hr z hz).clm_apply contDiffAt_const).sub
        ((hl z hz).clm_apply contDiffAt_const))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with t ht
    simp [H,ht]
  obtain ⟨h₁,h₁'⟩ := jump_dir hw hl hr hs he 1 Complex.I
  obtain ⟨h₂,h₂'⟩ := jump_dir hw hl hr hs he Complex.I 1
  have ha : exterior w b =ᵐ[volume] fun z =>
      dir 1 (F Complex.I) z - dir Complex.I (F 1) z - w z * curl b z := by
    filter_upwards [off_line] with z hz
    unfold F
    rw [local_product hw hs _ _ _ hz,local_product hw hs _ _ _ hz]
    unfold exterior curl
    ring
  have h₃ := right_real (hd Complex.I) (hk Complex.I)
  have h₄ := right_imaginary (hd 1) (hk 1)
  refine ⟨((h₁.sub h₂).sub hi).congr ha.symm,?_⟩
  rw [integral_congr_ae ha]
  have hb : ∫ z, dir 1 (F Complex.I) z = -∫ t : ℝ, H Complex.I (t * Complex.I) :=
    h₁'.trans h₃
  have hc : ∫ z, dir Complex.I (F 1) z = 0 := h₂'.trans h₄
  have hp : Integrable (fun z => dir 1 (F Complex.I) z - dir Complex.I (F 1) z) := h₁.sub h₂
  rw [integral_sub hp hi]
  have hm : Integrable (dir 1 (F Complex.I)) := h₁
  have hn : Integrable (dir Complex.I (F 1)) := h₂
  rw [integral_sub hm hn]
  change (∫ z, w z * curl b z) = - ((∫ z, dir 1 (F Complex.I) z) -
    (∫ z, dir Complex.I (F 1) z) - (∫ z, w z * curl b z)) - ∫ t : ℝ, H Complex.I (t * Complex.I)
  rw [hb,hc]
  ring

end Half
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
