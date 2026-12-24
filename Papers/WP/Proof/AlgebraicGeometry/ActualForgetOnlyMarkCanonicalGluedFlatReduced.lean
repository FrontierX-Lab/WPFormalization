import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalAffineContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalAffineFlatReduced
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso

/-! Flatness and reduced geometric fibres of the glued original canonical contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h

private def affineSpectra (B : Scheme.{0}) : B.OpenCover :=
  Scheme.Cover.mkOfCovers B.affineOpens (fun i => Spec Γ(B, i.val))
    (fun i => stableAffineOpenBase i) (by
      intro x
      obtain ⟨i, z, hz⟩ := B.directedAffineCover.exists_eq x
      refine ⟨i, ?_⟩
      change x ∈ Set.range i.property.fromSpec
      rw [i.property.range_fromSpec, ← hz]
      exact z.property) (fun i => (inferInstance : IsOpenImmersion (stableAffineOpenBase i)))

/-- A property local on the target of the glued projection can be checked
on the actual canonical contraction over each affine open of the base. -/
theorem actualForgetOnlyMarkCanonicalGlued_of_affine
    (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    (hP : ∀ i : S.affineOpens, P (actualForgetOnlyMarkCanonicalAffineProjection F i)) :
    P (q s F h) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := P) (affineSpectra S)).mpr
  intro i
  change P (pullback.snd (q s F h) (stableAffineOpenBase i))
  have H := actualForgetOnlyMarkCanonicalAffineGlued_cartesian s F h i
  rw [← P.cancel_left_of_respectsIso H.isoPullback.hom, H.isoPullback_hom_snd]
  exact hP i

/-- The actual global canonical image after forgetting the only marking is flat over
the arbitrary locally Noetherian complex base and all its field fibres are reduced. -/
theorem actualForgetOnlyMarkCanonicalGlued_flatReduced :
    Flat (q s F h) ∧ GeometricallyReduced (q s F h) := by
  constructor
  · apply actualForgetOnlyMarkCanonicalGlued_of_affine s F h (P := @Flat)
    intro i
    let _ : IsNoetherianRing Γ(S, i.val) := IsLocallyNoetherian.component_noetherian i
    let _ : Algebra ℂ Γ(S, i.val) := (openGroundConstants s i.val).hom.toAlgebra
    exact (actualForgetOnlyMarkCanonicalAffine_flatReduced (stableFamilyAffineOpen F i)
      (actualStableCanonicalFiniteFrames_arbitraryBase (stableFamilyAffineOpen F i)) h).1
  · rw [GeometricallyReduced.eq_geometrically]
    apply actualForgetOnlyMarkCanonicalGlued_of_affine s F h (P := geometrically IsReduced)
    intro i
    let _ : IsNoetherianRing Γ(S, i.val) := IsLocallyNoetherian.component_noetherian i
    let _ : Algebra ℂ Γ(S, i.val) := (openGroundConstants s i.val).hom.toAlgebra
    have hred := (actualForgetOnlyMarkCanonicalAffine_flatReduced (stableFamilyAffineOpen F i)
      (actualStableCanonicalFiniteFrames_arbitraryBase (stableFamilyAffineOpen F i)) h).2
    exact hred.geometrically_isReduced

/-- Separation on the actual affine images follows from the closed image immersion
and the separated coefficient morphism of each section Proj. -/
theorem actualForgetOnlyMarkCanonicalGlued_separated : IsSeparated (q s F h) := by
  apply actualForgetOnlyMarkCanonicalGlued_of_affine s F h (P := @IsSeparated)
  intro i
  unfold actualForgetOnlyMarkCanonicalAffineProjection gradedProjToCoefficients
  infer_instance

private theorem constantsDescend {K : Type} [Field K] {V Y : Scheme.{0}} [IsReduced Y]
    (f : V ⟶ Y) [IsProper f] [Surjective f] (p : Y ⟶ Spec (CommRingCat.of K))
    (hV : Function.Bijective (GroundSections.constants (f ≫ p))) :
    Function.Bijective (GroundSections.constants p) := by
  let _ : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have hinj : Function.Injective f.appTop := f.app_injective ⊤
  rw [← GroundSections.constants_naturality] at hV
  constructor
  · intro a b hab
    exact hV.injective (congrArg (fun z => f.appTop z) hab)
  · intro z
    obtain ⟨a, ha⟩ := hV.surjective (f.appTop z)
    exact ⟨a, hinj ha⟩

private abbrev c := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h

/-- After forgetting the only mark, every field fibre of the glued image
has exactly the given field as its ring of global functions. -/
theorem actualForgetOnlyMarkCanonicalGlued_constants
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    Function.Bijective (GroundSections.constants (pullback.snd (q s F h) y)) := by
  obtain ⟨hp, hs⟩ := actualForgetOnlyMarkCanonicalAffineGluedComparison_properSurjective s F h
  let _ : IsProper (c s F h) := hp
  let _ : Surjective (c s F h) := hs
  obtain ⟨hf, hr⟩ := actualForgetOnlyMarkCanonicalGlued_flatReduced s F h
  let _ : Flat (q s F h) := hf
  let _ : GeometricallyReduced (q s F h) := hr
  let f := actualBaseChangedRelativeMap (c s F h) (q s F h) y
  have H := (isPullback_actualBaseChangedRelativeMap (c s F h) (q s F h) y).flip
  let _ : IsProper f := MorphismProperty.of_isPullback (P := @IsProper) H hp
  let _ : Surjective f := MorphismProperty.of_isPullback (P := @Surjective) H hs
  apply constantsDescend f
  have he : c s F h ≫ q s F h = F.prestable.projection :=
    actualForgetOnlyMarkCanonicalAffineGluedComparison_over s F h
  unfold f
  rw [actualBaseChangedRelativeMap_snd, he]
  exact (F.prestable.geometricFibres K y).constants

end WP.AlgebraicGeometry.MarkedCurves
