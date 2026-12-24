import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNChart

/-! Change of variables for a local lift from physical FN coordinates to a curve chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {d : ℕ} {Q : Type} {p π : RealModel d → Q} {D : Set (RealModel d)}
local notation "E" => RealModel d

/-- A differentiable branch need only be specified on a measurable part of the FN chart. -/
structure Branch (D : Set E) (p π : E → Q) where
  source : Set E
  inside : source ⊆ D
  measurable : MeasurableSet source
  lift : E → E
  deriv : E → E →L[ℝ] E
  smooth : ∀ x ∈ source, HasFDerivWithinAt lift (deriv x) source x
  inj : InjOn lift source
  projects : ∀ x ∈ source, π (lift x) = p x

namespace Branch

variable (B : Branch D p π)

def target : Set E := B.lift '' B.source

theorem target_measurable : MeasurableSet B.target :=
  measurable_image_of_fderivWithin B.measurable B.smooth B.inj

theorem target_subset : B.target ⊆ π ⁻¹' (p '' D) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,B.inside hx,(B.projects x hx).symm⟩

def jacobian (v : E → ℝ) : E → ℝ≥0∞ :=
  B.source.indicator (fun x => ENNReal.ofReal |(B.deriv x).det| * ENNReal.ofReal (v (B.lift x)))

theorem jacobian_measurable {v : E → ℝ} (hv : Measurable v) :
    AEMeasurable (B.jacobian v) volume := by
  have hc : ContinuousOn B.lift B.source := fun x hx => (B.smooth x hx).continuousWithinAt
  exact (aemeasurable_indicator_iff B.measurable).mpr
    ((aemeasurable_ofReal_abs_det_fderivWithin volume B.measurable B.smooth).mul
      ((ENNReal.measurable_ofReal.comp hv).comp_aemeasurable (hc.aemeasurable B.measurable)))

variable [MeasurableSpace Q]

theorem jacobian_integral (v : E → ℝ) (hp : Measurable p) {A : Set Q} (hA : MeasurableSet A) :
    (∫⁻ x in p ⁻¹' A, B.jacobian v x) =
      ∫⁻ y in B.target ∩ π ⁻¹' A, ENNReal.ofReal (v y) := by
  have he : B.lift '' (B.source ∩ p ⁻¹' A) = B.target ∩ π ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,ha⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,by rw [mem_preimage,B.projects x hx]; exact ha⟩
    · rintro ⟨⟨x,hx,rfl⟩,ha⟩
      rw [mem_preimage,B.projects x hx] at ha
      exact ⟨x,⟨hx,ha⟩,rfl⟩
  rw [jacobian, setLIntegral_indicator B.measurable, ← he,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (B.measurable.inter (hp hA))
      (f' := B.deriv) (fun x hx => (B.smooth x hx.1).mono inter_subset_left)
      (B.inj.mono inter_subset_left)]

end Branch

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
