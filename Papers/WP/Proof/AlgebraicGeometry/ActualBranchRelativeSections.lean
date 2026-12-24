import Papers.WP.Proof.AlgebraicGeometry.ActualBranchRelativeNormalization

/-! Affine chart finiteness tests for the actual morphism out of relative normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {X D : Scheme.{0}}

theorem finite_normalization_app (g : X ⟶ D) [QuasiCompact g] [QuasiSeparated g]
    {U : D.Opens} (hU : IsAffineOpen U)
    (h : letI := (g.app U).hom.toAlgebra
         Module.Finite Γ(D, U) (integralClosure Γ(D, U) Γ(X, g ⁻¹ᵁ U))) :
    (g.fromNormalization.app U).hom.Finite := by
  let _ := (g.app U).hom.toAlgebra
  rw [g.fromNormalization_app hU, CommRingCat.hom_comp]
  exact (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (g.normalizationObjIso hU).inv).surjective).comp
      (RingHom.finite_algebraMap.mpr h)

theorem finite_basis (g : X ⟶ D) [IsAffineHom g]
    (h : ∀ x : D, ∃ U : D.Opens, x ∈ U ∧ IsAffineOpen U ∧ (g.app U).hom.Finite) :
    IsFinite g := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsFinite)
  intro x
  obtain ⟨U, hx, hU, hf⟩ := h x
  refine ⟨U, hx, ?_⟩
  have : IsAffine U := hU
  rw [HasAffineProperty.iff_of_isAffine (P := @IsFinite)]
  refine ⟨hU.preimage g, ?_⟩
  rw [morphismRestrict_appTop, CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso]
  change (g.app (U.ι ''ᵁ ⊤)).hom.Finite
  rwa [Scheme.Opens.ι_image_top]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
