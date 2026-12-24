import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGluedGeometricNodal
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGluedProper
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalAlgebraicFieldReflection
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageNodalChartCover
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFibreCohomologyFieldChange

/-! The original glued contraction has nodal fibres over every field point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h

/-- All original field fibres satisfy the local smooth-or-node condition. -/
theorem actualForgetOnlyMarkCanonicalGlued_fieldNodal : HasActualNodalFieldFibres (q s F h) := by
  intro K _ y
  obtain ⟨a, _⟩ := Spec.map_surjective (y ≫ s)
  let : CharZero K := charZero_of_injective_ringHom a.hom.injective
  let : LocallyOfFinitePresentation (q s F h) := actualForgetOnlyMarkCanonicalGlued_lfp s F h
  let : LocallyOfFinitePresentation (pullback.snd (q s F h) y) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  let b := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  exact actualAtWorstNodal_of_algebraicFieldPullback
    (actualFibreFieldProjection_isPullback (L := AlgebraicClosure K) (q s F h) y)
    (actualForgetOnlyMarkCanonicalGlued_geometricFibreNodal s F h (AlgebraicClosure K) (b ≫ y))

end WP.AlgebraicGeometry.MarkedCurves
