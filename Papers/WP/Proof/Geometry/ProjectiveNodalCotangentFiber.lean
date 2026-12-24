import Papers.WP.Proof.Geometry.ProjectiveNodalHolomorphic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Actual relative tangent and cotangent fibers at the four marked sections.
These are kernels/duals of the differential of the previously constructed proper
holomorphic parameter map, not abstract line-space fields. No vector-bundle or
Chern-class realization is asserted by this pointwise construction. -/

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open scoped Manifold ContDiff

def parameterDifferential (p : Total) : TangentSpace 𝓘(ℂ, ℂ × ℂ) p →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) parameter p

def sectionDifferential (i : Fin 4) (t : ℂ) :
    ℂ →L[ℂ] TangentSpace 𝓘(ℂ, ℂ × ℂ) (sectionMap i t) :=
  mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) (sectionMap i) t

/-- The actual section differential splits the actual parameter differential. -/
theorem parameterDifferential_comp_sectionDifferential (i : Fin 4) (t : ℂ) :
    (parameterDifferential (sectionMap i t)).comp (sectionDifferential i t) =
      ContinuousLinearMap.id ℂ ℂ := by
  change (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) parameter (sectionMap i t)).comp
    (mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) (sectionMap i) t) = _
  rw [← mfderiv_comp t (parameter_complex_analytic.mdifferentiableAt (by simp))
    ((sectionMap_complex_analytic i).mdifferentiableAt (by simp))]
  have he : parameter ∘ sectionMap i = id := rfl
  rw [he]
  exact mfderiv_id

theorem sectionDifferential_rightInverse (i : Fin 4) (t : ℂ) :
    Function.RightInverse (sectionDifferential i t) (parameterDifferential (sectionMap i t)) := by
  intro v
  exact congrArg (fun f : ℂ →L[ℂ] ℂ => f v)
    (parameterDifferential_comp_sectionDifferential i t)

theorem parameterDifferential_surjective_at_mark (i : Fin 4) (t : ℂ) :
    Function.Surjective (parameterDifferential (sectionMap i t)) :=
  (sectionDifferential_rightInverse i t).surjective

/-- The actual tangent vectors in the fiber direction. -/
abbrev verticalTangent (p : Total) := (parameterDifferential p).ker

theorem total_tangent_complex_finrank (p : Total) :
    Module.finrank ℂ (TangentSpace 𝓘(ℂ, ℂ × ℂ) p) = 2 := by
  change Module.finrank ℂ (ℂ × ℂ) = 2
  simp [Module.finrank_prod]

theorem verticalTangent_at_mark_finrank (i : Fin 4) (t : ℂ) :
    Module.finrank ℂ (verticalTangent (sectionMap i t)) = 1 := by
  have h := (parameterDifferential (sectionMap i t)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (parameterDifferential_surjective_at_mark i t),
    finrank_top, Module.finrank_self, total_tangent_complex_finrank] at h
  change 1 + Module.finrank ℂ (verticalTangent (sectionMap i t)) = 2 at h
  omega

/-- The true relative cotangent vector space at a marked smooth point of a fiber. -/
abbrev markingCotangentFiber (i : Fin 4) (t : ℂ) :=
  Module.Dual ℂ (verticalTangent (sectionMap i t))

theorem markingCotangentFiber_finrank (i : Fin 4) (t : ℂ) :
    Module.finrank ℂ (markingCotangentFiber i t) = 1 := by
  rw [Subspace.dual_finrank_eq]
  exact verticalTangent_at_mark_finrank i t

/-- A canonical splitting projection onto vertical vectors, using the actual section. -/
def verticalProjection (i : Fin 4) (t : ℂ) :
    TangentSpace 𝓘(ℂ, ℂ × ℂ) (sectionMap i t) →L[ℂ]
      TangentSpace 𝓘(ℂ, ℂ × ℂ) (sectionMap i t) :=
  ContinuousLinearMap.id ℂ _ - (sectionDifferential i t).comp
    (parameterDifferential (sectionMap i t))

theorem verticalProjection_mem (i : Fin 4) (t : ℂ)
    (v : TangentSpace 𝓘(ℂ, ℂ × ℂ) (sectionMap i t)) :
    verticalProjection i t v ∈ verticalTangent (sectionMap i t) := by
  change parameterDifferential (sectionMap i t)
    (v - sectionDifferential i t (parameterDifferential (sectionMap i t) v)) = 0
  rw [map_sub, sectionDifferential_rightInverse i t, sub_self]

theorem verticalProjection_eq_self (i : Fin 4) (t : ℂ)
    (v : verticalTangent (sectionMap i t)) : verticalProjection i t v.val = v.val := by
  change v.val - sectionDifferential i t (parameterDifferential (sectionMap i t) v.val) = v.val
  have hv : parameterDifferential (sectionMap i t) v.val = 0 := v.property
  rw [hv, map_zero, sub_zero]

end WP.Geometry.ProjectiveNodal
