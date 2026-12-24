import Papers.WP.Proof.External.Classical.ScalarPlanarSard
import Papers.WP.Proof.Geometry.ClosedConvexGeodesicDomainBoundary
import Papers.WP.Proof.Geometry.JointCarrierFlux.AxisSpeed
import Papers.WP.Proof.Spectral.ActualQuotientPDE
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Simultaneous regular values up to the physical geodesic boundary. The
two-dimensional classical Sard input is applied upstairs. The countable
boundary atlas and its one-dimensional Sard estimates are handled in Lean. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicModel Axial ConvexDomain
open WP.V5.Task2.CriticalMoving

/-- The upper-plane level has nonzero differential everywhere on the closed
piece and is transverse to its actual geodesic boundary. -/
def RegularRelativeLevel (C : Set ℍ) (f : ℂ → ℝ) (r : ℝ) : Prop :=
  (∀ x : ℍ, x ∈ C → f (x : ℂ) = r → fderiv ℝ f (x : ℂ) ≠ 0) ∧
  ∀ x ∈ frontier C, f (x : ℂ) = r →
    ∃ (A : SL(2, ℝ)) (U : Set ℍ),
      IsOpen U ∧ x ∈ U ∧ U ∩ frontier C = U ∩ range (conjugateAxis A) ∧
      ∀ t : ℝ, conjugateAxis A t = x →
        deriv (fun s : ℝ => f (conjugateAxis A s : ℍ)) t ≠ 0

private theorem scalar_critical_values_null {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    volume (f '' {t : ℝ | deriv f t = 0}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv f t))
  · intro t _
    exact (hf t).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  · intro t ht
    change deriv f t = 0 at ht
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using ht

private theorem differentiable_along_conjugateAxis {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f ActualPDE.upperHalfPlaneSet) (A : SL(2, ℝ)) :
    Differentiable ℝ (fun t : ℝ => f (conjugateAxis A t : ℍ)) := by
  intro t
  have ho : IsOpen ActualPDE.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have ht : (conjugateAxis A t : ℂ) ∈ ActualPDE.upperHalfPlaneSet :=
    (conjugateAxis A t).im_pos
  apply DifferentiableAt.comp t
    ((hf.contDiffAt (ho.mem_nhds ht)).differentiableAt (by simp))
  exact (WP.V5.Stage1.JointCarrierFlux.contDiff_conjugateAxis_coe A).differentiable
    (by simp) t

/-- Almost every real value is regular for the original closed piece and
its geodesic boundary, for any smooth ambient scalar lift. -/
theorem ae_regularRelativeLevel (C : Set ℍ) (hC : LocallyGeodesicBoundary C)
    (hsard : WP.External.Classical.ScalarPlanarSard)
    (f : ℂ → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f ActualPDE.upperHalfPlaneSet) :
    ∀ᵐ r : ℝ ∂volume, RegularRelativeLevel C f r := by
  classical
  let Z := f '' {x ∈ ActualPDE.upperHalfPlaneSet | fderiv ℝ f x = 0}
  have ho : IsOpen ActualPDE.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have hZ : volume Z = 0 :=
    hsard _ ho f (hf.of_le (by simp))
  choose A U hU hmem hEq using fun x : frontier C => hC x x.property
  obtain ⟨T, hT, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof (frontier C)).elim_countable_subcover
      U hU (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  let q (i : frontier C) (t : ℝ) : ℝ := f (conjugateAxis (A i) t : ℍ)
  let W := ⋃ i ∈ T, (q i) '' {t : ℝ | deriv (q i) t = 0}
  have hW : volume W = 0 := (measure_biUnion_null_iff hT).mpr
    fun i _ => scalar_critical_values_null (differentiable_along_conjugateAxis hf (A i))
  have hAZ : ∀ᵐ r : ℝ ∂volume, r ∉ Z := by
    rw [ae_iff]
    simpa using hZ
  have hAW : ∀ᵐ r : ℝ ∂volume, r ∉ W := by
    rw [ae_iff]
    simpa using hW
  filter_upwards [hAZ, hAW] with r hrZ hrW
  refine ⟨?_, ?_⟩
  · intro x _ hx hcrit
    exact hrZ ⟨(x : ℂ), ⟨x.im_pos, hcrit⟩, hx⟩
  · intro x hx hxlevel
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hiT, hxU⟩ := mem_iUnion.mp hi
    refine ⟨A i, U i, hU i, hxU, hEq i, ?_⟩
    intro t ht hcrit
    apply hrW
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiT, t, hcrit, ?_⟩⟩
    change (f (conjugateAxis (A i) t : ℍ)) = r
    rwa [ht]

end WP.Spectral.RelativeGeodesic
