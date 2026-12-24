import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointDiagonalOpenCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeSliceLocalRepresentability
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeSliceYonedaRestriction

/-! The original marked stable diagonal over arbitrary complex base schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} (F G : StableMarkedCurveFamily S 1 1)

private theorem localRepresentative_property
    (H : Sheaf (Scheme.zariskiTopology.over S) (Type 0))
    (Y : Over S) (eY : H.obj.RepresentableBy Y) (U : S.OpenCover.{0})
    (X : ∀ i : U.I₀, Over (U.X i))
    (e : ∀ i, yoneda.obj (X i) ≅ (Over.map (U.f i)).op ⋙ H.obj)
    (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    (hX : ∀ i, P (X i).hom) : P Y.hom := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := P) U]
  intro i
  let W := (Over.pullback (U.f i)).obj Y
  let a : yoneda.obj W ≅ (Over.map (U.f i)).op ⋙ H.obj :=
    (actualSchemeSliceYonedaRestriction (U.f i) Y).symm ≪≫
      Functor.isoWhiskerLeft (Over.map (U.f i)).op eY.toIso
  let d : W ≅ X i := actualSchemeSliceRepresentativeIso a (e i)
  let d' := (Over.forget _).mapIso d
  have hd : d'.hom ≫ (X i).hom = U.pullbackHom Y.hom i := Over.w d.hom
  rw [← hd, P.cancel_left_of_respectsIso d'.hom]
  exact hX i

/-- For two original stable one-pointed genus-one families over any complex scheme, the sheaf
of marked isomorphisms is represented by a finite formally unramified scheme over that base. -/
theorem exists_actualStableOnePoint_finite_formallyUnramified_diagonal
    (p : S ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ Y : Over S,
      Nonempty ((actualStableMarkedIsomorphismZariskiSheaf F G).obj.RepresentableBy Y) ∧
      IsFinite Y.hom ∧ FormallyUnramified Y.hom := by
  let C := actualStableOnePointDiagonalOpenChart F G p
  let H := actualStableMarkedIsomorphismZariskiSheaf F G
  let U : S.OpenCover.{0} := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion)
    S (fun z => (C z).base) (fun z => (C z).arrow)
    (fun z => ⟨z, (C z).covers⟩) (fun z => (C z).openImmersion)
  let X : ∀ i : U.I₀, Over (U.X i) := fun i => (C i).representative
  let e : ∀ i, yoneda.obj (X i) ≅ (Over.map (U.f i)).op ⋙ H.obj := fun i => (C i).points
  have hH := actualSchemeSlice_representable_of_localRepresentatives H U X e
  obtain ⟨Y, ⟨eY⟩⟩ := hH.has_representation
  refine ⟨Y, ⟨eY⟩, ?_, ?_⟩
  · exact localRepresentative_property H Y eY U X e (@IsFinite) (fun i => (C i).finite)
  · exact localRepresentative_property H Y eY U X e (@FormallyUnramified)
      (fun i => (C i).unramified)

/-- The same scheme represents the original fppf isomorphism sheaf, whose underlying presheaf
of genuine Cartesian isomorphisms is independent of the topology. -/
theorem exists_actualStableOnePoint_finite_formallyUnramified_fppfDiagonal
    (p : S ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ Y : Over S,
      Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y) ∧
      IsFinite Y.hom ∧ FormallyUnramified Y.hom :=
  exists_actualStableOnePoint_finite_formallyUnramified_diagonal F G p

end WP.AlgebraicGeometry.MarkedCurves
