import Papers.WP.Proof.External.Classical.ActualCofinalIntegralSectionFlag

/-! Recognizing an integral scheme by one schematically dense affine prime chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}

/-- For a closed immersion the actual preimage of a prime affine chart is integral. -/
theorem integral_open_of_prime (i : T ⟶ W) [IsClosedImmersion i] (U : W.affineOpens)
    (hp : (i.ker.ideal U).IsPrime) : IsIntegral (i ⁻¹ᵁ U.val).toScheme := by
  rw [Scheme.Hom.ker_apply] at hp
  let V := i ⁻¹ᵁ U.val
  let _ : IsAffine V.toScheme := U.property.preimage i
  let e := RingHom.quotientKerEquivOfSurjective (f := (i.app U.val).hom)
    (i.app_surjective U.val U.property)
  let _ : IsDomain Γ(T, V) := Function.Injective.isDomain e.symm e.symm.injective
  let _ : IsDomain Γ(V.toScheme, ⊤) := by
    change IsDomain Γ(T, V.ι ''ᵁ ⊤)
    rw [V.ι_image_top]
    infer_instance
  let _ : Nonempty ↥V.toScheme := by
    by_contra! h
    have he : (⊤ : V.toScheme.Opens) = ⊥ := by
      apply bot_unique
      intro x _
      exact isEmptyElim x
    have hh : Subsingleton Γ(V.toScheme, ⊤) := by rw [he]; infer_instance
    exact not_nontrivial_iff_subsingleton.mpr hh inferInstance
  exact isIntegral_of_isAffine_of_isDomain V.toScheme

/-- A schematically dense integral source detects both reducedness and irreducibility. -/
theorem integral_of_schematic_dominance (i : T ⟶ W)
    [QuasiCompact i] [IsSchemeTheoreticallyDominant i] [IsIntegral T] : IsIntegral W := by
  let _ := IsSchemeTheoreticallyDominant.isReduced i
  have h : IsIrreducible (Set.range i) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ ↥T).image _ i.continuous.continuousOn
  let _ : IrreducibleSpace ↥W := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set W)
    rw [← i.denseRange.closure_eq]
    exact h.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced W

end WP.NefFoundations
