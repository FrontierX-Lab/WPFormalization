import Papers.WP.Proof.Geometry.ProjectiveFourPointHolomorphic
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Bundle Set Topology
open scoped Manifold ContDiff Bundle

instance fourPointSecondCountable : SecondCountableTopology FourPointTotal :=
  ChartedSpace.secondCountable_of_sigmaCompact (ℂ × ℂ) FourPointTotal

def fourPointParameterDifferential (p : FourPointTotal) :
    TangentSpace 𝓘(ℂ, ℂ × ℂ) p →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) fourPointParameter p

def fourPointSectionDifferential (a : Fin 4) (b : PLine) :
    ℂ →L[ℂ] TangentSpace 𝓘(ℂ, ℂ × ℂ) (fourPointSection a b) :=
  mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) (fourPointSection a) b

theorem fourPointDifferential_split (a : Fin 4) (b : PLine) :
    (fourPointParameterDifferential (fourPointSection a b)).comp
      (fourPointSectionDifferential a b) = ContinuousLinearMap.id ℂ ℂ := by
  change (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) fourPointParameter (fourPointSection a b)).comp
    (mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) (fourPointSection a) b) = _
  rw [← mfderiv_comp b (fourPointParameter_analytic.mdifferentiableAt (by simp))
    ((fourPointSection_analytic a).mdifferentiableAt (by simp))]
  have he : fourPointParameter ∘ fourPointSection a = id := funext (fourPointParameter_section a)
  rw [he]
  exact mfderiv_id

theorem fourPointDifferential_rightInverse (a : Fin 4) (b : PLine) :
    Function.RightInverse (fourPointSectionDifferential a b)
      (fourPointParameterDifferential (fourPointSection a b)) := by
  intro v
  exact congrArg (fun f : ℂ →L[ℂ] ℂ => f v) (fourPointDifferential_split a b)

theorem fourPointDifferential_surjective_at_mark (a : Fin 4) (b : PLine) :
    Function.Surjective (fourPointParameterDifferential (fourPointSection a b)) :=
  (fourPointDifferential_rightInverse a b).surjective

abbrev fourPointVerticalTangent (p : FourPointTotal) := (fourPointParameterDifferential p).ker

theorem fourPoint_tangent_complex_finrank (p : FourPointTotal) :
    Module.finrank ℂ (TangentSpace 𝓘(ℂ, ℂ × ℂ) p) = 2 := by
  change Module.finrank ℂ (ℂ × ℂ) = 2
  simp [Module.finrank_prod]

theorem fourPoint_vertical_at_mark_finrank (a : Fin 4) (b : PLine) :
    Module.finrank ℂ (fourPointVerticalTangent (fourPointSection a b)) = 1 := by
  have h := (fourPointParameterDifferential (fourPointSection a b)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (fourPointDifferential_surjective_at_mark a b),
    finrank_top, Module.finrank_self, fourPoint_tangent_complex_finrank] at h
  change 1 + Module.finrank ℂ (fourPointVerticalTangent (fourPointSection a b)) = 2 at h
  omega

def fourPointSectionMap (a : Fin 4) :
    ContMDiffMap 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) PLine FourPointTotal ω :=
  ⟨fourPointSection a, fourPointSection_analytic a⟩

/-- Actual pullback of the total-space tangent bundle along a marked section. -/
abbrev MarkedAmbientTangent (a : Fin 4) :=
  fourPointSectionMap a *ᵖ (TangentSpace 𝓘(ℂ, ℂ × ℂ) : FourPointTotal → Type)

instance markedAmbientAdd (a : Fin 4) : (b : PLine) → AddCommGroup (MarkedAmbientTangent a b) :=
  fun b => inferInstanceAs (AddCommGroup (TangentSpace 𝓘(ℂ, ℂ × ℂ) (fourPointSectionMap a b)))
instance markedAmbientModule (a : Fin 4) : (b : PLine) → Module ℂ (MarkedAmbientTangent a b) :=
  fun b => inferInstanceAs (Module ℂ (TangentSpace 𝓘(ℂ, ℂ × ℂ) (fourPointSectionMap a b)))

abbrev markedAmbient_fiberBundle (a : Fin 4) : FiberBundle (ℂ × ℂ) (MarkedAmbientTangent a) :=
  inferInstance
theorem markedAmbient_vectorBundle (a : Fin 4) : VectorBundle ℂ (ℂ × ℂ) (MarkedAmbientTangent a) :=
  inferInstance
theorem markedAmbient_analyticBundle (a : Fin 4) :
    ContMDiffVectorBundle ω (ℂ × ℂ) (MarkedAmbientTangent a) 𝓘(ℂ) := inferInstance

theorem markedAmbient_fiber_actual (a : Fin 4) (b : PLine) :
    MarkedAmbientTangent a b = TangentSpace 𝓘(ℂ, ℂ × ℂ) (fourPointSection a b) := rfl

def fourPointVerticalProjection (a : Fin 4) (b : PLine) :
    TangentSpace 𝓘(ℂ, ℂ × ℂ) (fourPointSection a b) →L[ℂ]
      TangentSpace 𝓘(ℂ, ℂ × ℂ) (fourPointSection a b) :=
  ContinuousLinearMap.id ℂ _ - (fourPointSectionDifferential a b).comp
    (fourPointParameterDifferential (fourPointSection a b))

theorem fourPointVerticalProjection_mem (a : Fin 4) (b : PLine)
    (v : TangentSpace 𝓘(ℂ, ℂ × ℂ) (fourPointSection a b)) :
    fourPointVerticalProjection a b v ∈ fourPointVerticalTangent (fourPointSection a b) := by
  change fourPointParameterDifferential (fourPointSection a b)
    (v - fourPointSectionDifferential a b (fourPointParameterDifferential (fourPointSection a b) v)) = 0
  rw [map_sub, fourPointDifferential_rightInverse a b, sub_self]

theorem fourPointVerticalProjection_eq_self (a : Fin 4) (b : PLine)
    (v : fourPointVerticalTangent (fourPointSection a b)) :
    fourPointVerticalProjection a b v.val = v.val := by
  change v.val - fourPointSectionDifferential a b
    (fourPointParameterDifferential (fourPointSection a b) v.val) = v.val
  have hv : fourPointParameterDifferential (fourPointSection a b) v.val = 0 := v.property
  rw [hv, map_zero, sub_zero]

end WP.Geometry.ProjectiveNodal
