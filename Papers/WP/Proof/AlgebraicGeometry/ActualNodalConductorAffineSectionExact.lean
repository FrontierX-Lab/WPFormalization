import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorAffineSections
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! The structure-section exact sequence of the actual normalized conductor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]

private abbrev ν := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev i := actualNodalSingularι q
private abbrev a := pullback.fst (ν (X := X)) (i q)
private abbrev b := pullback.snd (ν (X := X)) (i q)
private abbrev square := pullback.condition (f := ν (X := X)) (g := i q)

variable (U : X.Opens)

private abbrev normalizedSections : CommRingCat :=
  Γ((actualGenericStalkCoproductMap X).normalization, (ν (X := X)) ⁻¹ᵁ U)

private abbrev singularSections : CommRingCat :=
  Γ(actualNodalSingularScheme q, (i q) ⁻¹ᵁ U)

private abbrev branchSections : CommRingCat :=
  Γ(pullback (ν (X := X)) (i q), (a q ≫ ν (X := X)) ⁻¹ᵁ U)

private abbrev restrictBranch := (a q).appLE ((ν (X := X)) ⁻¹ᵁ U) ((a q ≫ ν (X := X)) ⁻¹ᵁ U) le_rfl
private abbrev restrictOrigin := (b q).appLE ((i q) ⁻¹ᵁ U) ((a q ≫ ν (X := X)) ⁻¹ᵁ U)
  (by
    rewrite [square q]
    exact le_rfl)

/-- Restrict the original structure sections to the actual normalization
and to the actual reduced singular locus. -/
def actualNodalConductorAffineSectionPair :
    Γ(X, U) →+ (normalizedSections U × singularSections q U) :=
  ((ν (X := X)).app U).hom.toAddMonoidHom.prod ((i q).app U).hom.toAddMonoidHom

/-- The additive difference of the two genuine restrictions to the
normalized conductor, with its original section ring. -/
def actualNodalConductorAffineSectionDifference :
    (normalizedSections U × singularSections q U) →+ branchSections q U :=
  (restrictBranch q U).hom.toAddMonoidHom.comp (AddMonoidHom.fst _ _) -
    (restrictOrigin q U).hom.toAddMonoidHom.comp (AddMonoidHom.snd _ _)

set_option maxHeartbeats 1500000 in
-- Specializing the normalized conductor square to section rings involves categorical limits.
/-- On an original affine open, the actual normalized conductor gives
the exact sequence of the original normalization and branch sections. -/
theorem actualNodalConductorAffineSection_shortExact [CharZero K]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (hNodal : AtWorstNodal q)
    (hU : IsAffineOpen U) :
    Function.Injective (actualNodalConductorAffineSectionPair q U) ∧
      Function.Exact (actualNodalConductorAffineSectionPair q U)
        (actualNodalConductorAffineSectionDifference q U) ∧
      Function.Surjective (actualNodalConductorAffineSectionDifference q U) := by
  have h : IsPullback ((ν (X := X)).app U) ((i q).app U)
      (restrictBranch q U) (restrictOrigin q U) :=
    actualNodalNormalizedConductor_sectionPullback q hNodal U
  have hType := h.map (forget CommRingCat)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact Types.ext_of_isPullback hType (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  · intro x
    constructor
    · intro hz
      have hx : restrictBranch q U x.1 = restrictOrigin q U x.2 := sub_eq_zero.mp hz
      obtain ⟨y, h₁, h₂⟩ := Types.exists_of_isPullback hType x.1 x.2 hx
      exact ⟨y, Prod.ext h₁ h₂⟩
    · rintro ⟨y, rfl⟩
      apply sub_eq_zero.mpr
      exact ConcreteCategory.congr_hom h.w y
  · intro z
    let : IsFinite (ν (X := X)) := actualGenericStalkNormalization_isFinite q e
    let : IsClosedImmersion (a q) := inferInstance
    obtain ⟨w, hw⟩ := (a q).app_surjective _ (hU.preimage (ν (X := X))) z
    refine ⟨(w, 0), ?_⟩
    change restrictBranch q U w - restrictOrigin q U 0 = z
    rw [map_zero, sub_zero]
    change (a q).appLE _ _ le_rfl w = _
    rw [Scheme.Hom.appLE_eq_app]
    exact hw

end WP.AlgebraicGeometry.MarkedCurves
