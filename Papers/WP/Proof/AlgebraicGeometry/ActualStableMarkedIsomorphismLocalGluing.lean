import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismSheafCongr
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeSliceLocalRepresentability
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeSliceYonedaRestriction

/-! Gluing actual marked-isomorphism schemes from open local representatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S : Scheme.{0}} (F G : StableMarkedCurveFamily S g n)

/-- Two original families over a general base have an affine, locally finite-type
representative as soon as their pullbacks have such representatives on an open cover. -/
theorem exists_actualStableMarkedIsomorphism_of_localRepresentatives
    (U : S.OpenCover.{0})
    (h : ∀ i : U.I₀, ∃ Z : Over (U.X i),
      Nonempty ((actualStableMarkedIsomorphismZariskiSheaf (cartesianStableFamily F (U.f i))
        (cartesianStableFamily G (U.f i))).obj.RepresentableBy Z) ∧
      IsAffineHom Z.hom ∧ LocallyOfFiniteType Z.hom) :
    ∃ Y : Over S, Nonempty ((actualStableMarkedIsomorphismZariskiSheaf F G).obj.RepresentableBy Y) ∧
      IsAffineHom Y.hom ∧ LocallyOfFiniteType Y.hom := by
  classical
  choose Z hZ using h
  let H := actualStableMarkedIsomorphismZariskiSheaf F G
  let e : ∀ i, yoneda.obj (Z i) ≅ (Over.map (U.f i)).op ⋙ H.obj :=
    fun i => (Classical.choice (hZ i).1).toIso ≪≫
      (actualStableMarkedIsomorphismZariskiSheaf_cartesian F G (U.f i)).symm
  obtain ⟨Y, ⟨d⟩⟩ :=
    (actualSchemeSlice_representable_of_localRepresentatives H U Z e).has_representation
  have transfer (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
      (localP : ∀ i, P (Z i).hom) : P Y.hom := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := P) U]
    intro i
    let W := (Over.pullback (U.f i)).obj Y
    let e' : yoneda.obj W ≅ (Over.map (U.f i)).op ⋙ H.obj :=
      (actualSchemeSliceYonedaRestriction (U.f i) Y).symm ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (Over.map (U.f i)).op d.toIso
    let a : W ≅ Z i := actualSchemeSliceRepresentativeIso e' (e i)
    let b := (Over.forget _).mapIso a
    have hb : b.hom ≫ (Z i).hom = U.pullbackHom Y.hom i := Over.w a.hom
    rw [← hb, P.cancel_left_of_respectsIso b.hom]
    exact localP i
  exact ⟨Y, ⟨d⟩, transfer (@IsAffineHom) (fun i => (hZ i).2.1),
    transfer (@LocallyOfFiniteType) (fun i => (hZ i).2.2)⟩

end WP.AlgebraicGeometry.MarkedCurves
