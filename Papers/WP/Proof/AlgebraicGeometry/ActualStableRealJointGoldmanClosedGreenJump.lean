import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedGreenImag

/-! A compact scalar with a smooth jump across a single straight line. -/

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


theorem off_line : ∀ᵐ z : ℂ, z.re ≠ 0 := by
  have he : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0 := by
    rw [ae_iff,Measure.volume_eq_prod]
    refine measure_mono_null (t := ({0} : Set ℝ) ×ˢ (univ : Set ℝ)) ?_ ?_
    · exact fun y hy => ⟨not_not.mp hy,mem_univ _⟩
    rw [Measure.prod_prod,measure_singleton,zero_mul]
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae he

theorem indicator_germ {f : ℂ → ℝ} {z : ℂ} (h : z.re ≠ 0) :
    ((Ω).indicator f =ᶠ[𝓝 z] f ∧ z ∈ Ω) ∨
      ((Ω).indicator f =ᶠ[𝓝 z] 0 ∧ z ∉ Ω) := by
  rcases lt_or_gt_of_ne h with h|h
  · refine Or.inr ⟨?_,h.not_gt⟩
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).eventually_mem h] with y hy
    exact indicator_of_notMem (show y ∉ Ω from (show y.re < 0 from hy).not_gt) _
  refine Or.inl ⟨?_,h⟩
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem h] with y hy
  exact indicator_of_mem (show y ∈ Ω from hy) f

theorem jumped_partial {f g : ℂ → ℝ} (hc : HasCompactSupport f)
    (hk : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) (hr : ContDiff ℝ ∞ (f - (Ω).indicator g))
    (v : ℂ) :
    Integrable (fun z => fderiv ℝ f z v) ∧
      (∫ z, fderiv ℝ f z v) = ∫ z in Ω, fderiv ℝ g z v := by
  let r := f - (Ω).indicator g
  have hi : HasCompactSupport ((Ω).indicator g) :=
    IsCompact.of_isClosed_subset hk (isClosed_tsupport _)
      (closure_mono (by rw [support_indicator]; exact inter_subset_right))
  have he : (fun z => fderiv ℝ f z v) =ᵐ[volume]
      (fun z => fderiv ℝ r z v) + (Ω).indicator (fun z => fderiv ℝ g z v) := by
    filter_upwards [off_line] with z hz
    have ha (u : ℂ) : f u = r u + (Ω).indicator g u :=
      (sub_add_cancel (f u) ((Ω).indicator g u)).symm
    rcases indicator_germ (f := g) hz with ⟨hh,hy⟩ | ⟨hh,hy⟩
    · have ht : f =ᶠ[𝓝 z] (fun y => r y + g y) := by
        filter_upwards [hh] with t hh'
        rw [ha,hh']
      rw [ht.fderiv_eq,fderiv_fun_add (hr.differentiable (by simp) _)
        (hg.differentiable (by simp) _),Pi.add_apply,indicator_of_mem hy]
      rfl
    have ht : f =ᶠ[𝓝 z] r := by
      filter_upwards [hh] with t hh'
      rw [ha,hh',Pi.zero_apply,add_zero]
    rw [ht.fderiv_eq,Pi.add_apply,indicator_of_notMem hy,add_zero]
  obtain ⟨hr₁,hr₂⟩ := Radial.partial_integral hr (hc.sub hi) v
  have hg₁ := (Radial.partial_integral hg hk v).1.indicator measurable_right
  refine ⟨(hr₁.add hg₁).congr he.symm,?_⟩
  rw [integral_congr_ae he]
  simp only [Pi.add_apply,r]
  rw [integral_add hr₁ hg₁,hr₂,zero_add,integral_indicator measurable_right]

end Half
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
