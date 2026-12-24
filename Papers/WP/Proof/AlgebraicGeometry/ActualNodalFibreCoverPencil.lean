import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFibreDisconnectedPencil
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFinitePencilFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPrincipalFiniteProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres

/-! Finite flat projective pencils for nodal covers of stable families over local rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open TopologicalSpace WP.Geometry.NonzeroProjectiveLine WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {R : Type} [CommRing R] {X : Scheme.{0}} {g n : ℕ}

theorem flat {ρ : Polynomial ℂ →+* R} (f : X ⟶ Line ℂ R ρ) [IsFinite f]
    [Flat (f ≫ toBase ℂ R ρ)] [LocallyOfFinitePresentation (f ≫ toBase ℂ R ρ)]
    (h : HasActualNodalFieldFibres (f ≫ toBase ℂ R ρ)) : Flat f := by
  let p := toBase ℂ R ρ
  let _ : IsProper p := by
    let _ : IsProper (lineStructureMorphism ℂ) :=
      WP.Geometry.ProjectiveLineRigidity.lineStructure_proper ℂ
    exact inferInstanceAs (IsProper
      (pullback.snd (lineStructureMorphism ℂ) (basePoint ℂ R ρ)))
  apply actualFinite_flat_of_geometricBaseChange f p
  intro K _ _ _
  let c := Spec.algebraMap R K
  let q := pullback.snd (f ≫ p) c
  let _ : IsReduced (pullback (f ≫ p) c) := atWorstNodal_isReduced q (h K c)
  let e := (pullbackSymmetry p c).trans
    (actualOriginalRelativeLineFieldComparison (basePoint ℂ R ρ) c)
  let a := actualBaseChangedRelativeMap f p c
  let _ : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite)
    (isPullback_actualBaseChangedRelativeMap f p c).flip inferInstance
  exact (MorphismProperty.cancel_right_of_respectsIso @Flat a e.hom).mp
    (field_flat q (h K c) (a ≫ e.hom))

variable [IsLocalRing R] [Algebra ℂ R]

theorem pencil (F : StableMarkedCurveFamily (pt R) g n) (hr : 2 < 2 * g + n) :
    ∃ (ρ : Polynomial ℂ →+* R) (f : F.prestable.curve ⟶ Line ℂ R ρ),
      IsFinite f ∧ f ≫ toBase ℂ R ρ = F.prestable.projection := by
  obtain ⟨r,hr',ρ,f,_,hf,_⟩ :=
    exists_actualStableComplexPrincipalFiniteProjection F hr (IsLocalRing.closedPoint R)
  let S := Localization.Away r
  let p := F.prestable.projection
  let u := Spec.algebraMap R S
  have hu : IsUnit ((RingHom.id R) r) := IsLocalRing.notMem_maximalIdeal.mp hr'
  let v : S →+* R := IsLocalization.Away.lift (g := RingHom.id R) r hu
  let t := Spec.map (CommRingCat.ofHom v)
  have ht : t ≫ u = 𝟙 _ := by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = _
    rw [← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of R) using 2
    ext x
    exact IsLocalization.Away.lift_eq (S := S) (g := RingHom.id R) r hu x
  let a := pullback.lift (𝟙 _) (p ≫ t) (by
    rw [Category.id_comp,Category.assoc,ht,Category.comp_id] : (𝟙 _) ≫ p = (p ≫ t) ≫ u)
  have hp : IsPullback a p (pullback.snd p u) t := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p u)
    rw [pullback.lift_fst,ht]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨e,he,he',_⟩ := exists_actualFinitePencil_charts_baseChange hp f hf
  exact ⟨_,e,he,he'⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
