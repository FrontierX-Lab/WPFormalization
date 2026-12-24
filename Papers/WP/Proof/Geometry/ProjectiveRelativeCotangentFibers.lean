import Papers.WP.Proof.Geometry.ProjectiveFourPointDerivativeBundle
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Bundle
open scoped Manifold

/-- The dual of the actual vertical tangent space at a marked point. -/
abbrev MarkedCotangentFiber (a : Fin 4) (b : PLine) :=
  fourPointVerticalTangent (fourPointSection a b) →L[ℂ] ℂ

/-- Ambient covectors at the same marked point, before restriction to the fiber. -/
abbrev MarkedAmbientCotangentFiber (a : Fin 4) (b : PLine) :=
  TangentSpace 𝓘(ℂ, ℂ × ℂ) (fourPointSection a b) →L[ℂ] ℂ

def markedVerticalProjectionToKernel (a : Fin 4) (b : PLine) :
    TangentSpace 𝓘(ℂ, ℂ × ℂ) (fourPointSection a b) →L[ℂ]
      fourPointVerticalTangent (fourPointSection a b) :=
  (fourPointVerticalProjection a b).codRestrict _ (fourPointVerticalProjection_mem a b)

theorem markedVerticalProjectionToKernel_val (a : Fin 4) (b : PLine)
    (v : TangentSpace 𝓘(ℂ, ℂ × ℂ) (fourPointSection a b)) :
    (markedVerticalProjectionToKernel a b v).val = fourPointVerticalProjection a b v := rfl

theorem markedVerticalProjectionToKernel_self (a : Fin 4) (b : PLine)
    (v : fourPointVerticalTangent (fourPointSection a b)) :
    markedVerticalProjectionToKernel a b v.val = v :=
  Subtype.ext (fourPointVerticalProjection_eq_self a b v)

def markedCotangentRestriction (a : Fin 4) (b : PLine) :
    MarkedAmbientCotangentFiber a b →ₗ[ℂ] MarkedCotangentFiber a b where
  toFun α := α.comp (fourPointVerticalTangent (fourPointSection a b)).subtypeL
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def markedCotangentExtension (a : Fin 4) (b : PLine) :
    MarkedCotangentFiber a b →ₗ[ℂ] MarkedAmbientCotangentFiber a b where
  toFun α := α.comp (markedVerticalProjectionToKernel a b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem markedCotangentRestriction_extension (a : Fin 4) (b : PLine)
    (α : MarkedCotangentFiber a b) :
    markedCotangentRestriction a b (markedCotangentExtension a b α) = α := by
  ext v
  change α (markedVerticalProjectionToKernel a b v.val) = α v
  rw [markedVerticalProjectionToKernel_self]

theorem markedCotangentRestriction_surjective (a : Fin 4) (b : PLine) :
    Function.Surjective (markedCotangentRestriction a b) :=
  fun α => ⟨markedCotangentExtension a b α, markedCotangentRestriction_extension a b α⟩

/-- Pullback of a covector on the actual base tangent space by the actual differential. -/
def markedBaseCotangentPullback (a : Fin 4) (b : PLine) :
    (TangentSpace 𝓘(ℂ) b →L[ℂ] ℂ) →ₗ[ℂ] MarkedAmbientCotangentFiber a b where
  toFun β := β.comp (fourPointParameterDifferential (fourPointSection a b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem markedBaseCotangentPullback_injective (a : Fin 4) (b : PLine) :
    Function.Injective (markedBaseCotangentPullback a b) := by
  intro α β h
  apply ContinuousLinearMap.ext
  intro z
  have hz := congrArg (fun γ : MarkedAmbientCotangentFiber a b =>
    γ (fourPointSectionDifferential a b z)) h
  change α (fourPointParameterDifferential (fourPointSection a b)
    (fourPointSectionDifferential a b z)) =
    β (fourPointParameterDifferential (fourPointSection a b)
      (fourPointSectionDifferential a b z)) at hz
  have hr : (fourPointParameterDifferential (fourPointSection a b)
      (fourPointSectionDifferential a b z) : TangentSpace 𝓘(ℂ) b) = z :=
    fourPointDifferential_rightInverse a b z
  exact (congrArg α hr).symm.trans (hz.trans (congrArg β hr))

/-- The cotangent exact sequence at every marked point, including all three singular fibers.
The marked points themselves are smooth points of those fibers. -/
theorem markedCotangentRestriction_ker (a : Fin 4) (b : PLine) :
    (markedCotangentRestriction a b).ker = (markedBaseCotangentPullback a b).range := by
  ext α
  constructor
  · intro hα
    refine ⟨α.comp (fourPointSectionDifferential a b), ?_⟩
    ext v
    have hz := congrArg (fun γ : MarkedCotangentFiber a b =>
      γ (markedVerticalProjectionToKernel a b v)) hα
    change α (v - fourPointSectionDifferential a b
      (fourPointParameterDifferential (fourPointSection a b) v)) = 0 at hz
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  · rintro ⟨β, rfl⟩
    apply ContinuousLinearMap.ext
    intro v
    change β (fourPointParameterDifferential (fourPointSection a b) v.val) = 0
    rw [show fourPointParameterDifferential (fourPointSection a b) v.val = 0 from v.property]
    exact β.map_zero

def markedRelativeCotangentQuotientEquiv (a : Fin 4) (b : PLine) :
    (MarkedAmbientCotangentFiber a b ⧸ (markedBaseCotangentPullback a b).range) ≃ₗ[ℂ]
      MarkedCotangentFiber a b :=
  (Submodule.quotEquivOfEq _ _ (markedCotangentRestriction_ker a b).symm).trans
    ((markedCotangentRestriction a b).quotKerEquivOfSurjective
      (markedCotangentRestriction_surjective a b))

theorem markedRelativeCotangentQuotientEquiv_mk (a : Fin 4) (b : PLine)
    (α : MarkedAmbientCotangentFiber a b) :
    markedRelativeCotangentQuotientEquiv a b (Submodule.Quotient.mk α) =
      markedCotangentRestriction a b α := rfl

def markedCotangentAlgebraicDualEquiv (a : Fin 4) (b : PLine) :
    Module.Dual ℂ (fourPointVerticalTangent (fourPointSection a b)) ≃ₗ[ℂ]
      MarkedCotangentFiber a b := LinearMap.toContinuousLinearMap

theorem markedCotangentFiber_finrank (a : Fin 4) (b : PLine) :
    Module.finrank ℂ (MarkedCotangentFiber a b) = 1 := by
  rw [← (markedCotangentAlgebraicDualEquiv a b).finrank_eq,
    Subspace.dual_finrank_eq, fourPoint_vertical_at_mark_finrank]

end WP.Geometry.ProjectiveNodal
