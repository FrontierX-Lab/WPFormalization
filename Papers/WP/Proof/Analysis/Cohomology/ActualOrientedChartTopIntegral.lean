import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian

/-! Oriented change of coordinates for actual real top forms, with the
full finite stabilizer normalization on a linear quotient chart. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace WP.Geometry.Cohomology

/-- Evaluating the actual pullback of a real top form at a basis multiplies the
original coefficient by the signed determinant of the differential. -/
theorem realTopForm_comp_basis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (ω : E [⋀^Fin d]→L[ℝ] ℝ) (L : E →L[ℝ] E) :
    (ω.compContinuousLinearMap L) b = L.det * ω b := by
  let v : Fin d → E := L.toLinearMap ∘ b
  have h := congrArg (fun a : E [⋀^Fin d]→ₗ[ℝ] ℝ => a v)
    (ω.toAlternatingMap.eq_smul_basis_det b)
  change ω v = ω b • b.det v at h
  have hDet : b.det v = L.det := by
    change b.det (L.toLinearMap ∘ b) = L.toLinearMap.det
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  change ω v = L.det * ω b
  rw [h, hDet]
  exact mul_comm _ _

/-- The genuine Euclidean top-degree form integral, restricted to a chart domain. -/
def realChartTopIntegral {d : ℕ} (U : Set (Fin d → ℝ))
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin d]→L[ℝ] ℝ) : ℝ :=
  ∫ x in U, ω x (Pi.basisFun ℝ (Fin d))

set_option maxHeartbeats 450000 in
-- Keep the alternating-form coefficient aligned with the original Jacobian theorem.
/-- An injective coordinate map with orientation-preserving differential preserves the
genuine top-form integral when that form is pulled back. This applies to open chart changes. -/
theorem realChartTopIntegral_pullback {d : ℕ} (U : Set (Fin d → ℝ)) (hU : MeasurableSet U)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (D : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hf : InjOn f U) (hD : ∀ x ∈ U, HasFDerivWithinAt f (D x) U x)
    (hOrient : ∀ x ∈ U, 0 ≤ (D x).det)
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    realChartTopIntegral U (fun x => (ω (f x)).compContinuousLinearMap (D x)) =
      realChartTopIntegral (f '' U) ω := by
  unfold realChartTopIntegral
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU hD hf]
  apply setIntegral_congr_fun hU
  intro x hx
  change ((ω (f x)).compContinuousLinearMap (D x)) (Pi.basisFun ℝ (Fin d)) =
    |(D x).det| • (ω (f x)) (Pi.basisFun ℝ (Fin d))
  rw [realTopForm_comp_basis, abs_of_nonneg (hOrient x hx), smul_eq_mul]

/-- Change of coordinates between positively oriented open models for real top forms. -/
theorem realChartTopIntegral_openChange {d : ℕ}
    (f : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (D : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hD : ∀ x ∈ f.source, HasFDerivAt f (D x) x)
    (hOrient : ∀ x ∈ f.source, 0 < (D x).det)
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    realChartTopIntegral f.source (fun x => (ω (f x)).compContinuousLinearMap (D x)) =
      realChartTopIntegral f.target ω := by
  rw [← f.toPartialEquiv.image_source_eq_target]
  exact realChartTopIntegral_pullback f.source f.open_source.measurableSet f D f.injOn
    (fun x hx => (hD x hx).hasFDerivWithinAt) (fun x hx => (hOrient x hx).le) ω

/-- The normalized local top-form integral on a finite quotient chart, counting
the whole stabilizer group. -/
def finiteQuotientTopIntegral (G : Type) [Fintype G] {d : ℕ} (U : Set (Fin d → ℝ))
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin d]→L[ℝ] ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * realChartTopIntegral U ω

/-- The normalized top-form integral is invariant under each orientation-preserving
element of the original finite linear action on an invariant measurable chart domain. -/
theorem finiteQuotientTopIntegral_pullback {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* ((Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))) (g : G)
    (U : Set (Fin d → ℝ)) (hU : MeasurableSet U) (hDomain : (ρ g) '' U = U)
    (hOrient : 0 < (ρ g).toContinuousLinearMap.det)
    (ω : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    finiteQuotientTopIntegral G U (fun x => (ω (ρ g x)).compContinuousLinearMap (ρ g)) =
      finiteQuotientTopIntegral G U ω := by
  have h := realChartTopIntegral_pullback U hU (ρ g) (fun _ => (ρ g).toContinuousLinearMap)
    (ρ g).injective.injOn (fun _ _ => (ρ g).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    (fun _ _ => hOrient.le) ω
  rw [hDomain] at h
  unfold finiteQuotientTopIntegral
  rw [h]

end WP.Geometry.Cohomology
