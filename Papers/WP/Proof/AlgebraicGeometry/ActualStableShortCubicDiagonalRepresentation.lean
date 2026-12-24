import Papers.WP.Proof.AlgebraicGeometry.ActualStableShortCubicCartesianArrowNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassIsomorphismSchemeNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismSheaf
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineScalarTestsOverSpec

/-! Representation of the original stable short-cubic diagonal from its natural affine points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type} [CommRing R] [Algebra ℚ R] (A B A' B' : R)
  (h : ∀ I : Ideal R, I.IsPrime → ¬ (A ∈ I ∧ B ∈ I))
  (h' : ∀ I : Ideal R, I.IsPrime → ¬ (A' ∈ I ∧ B' ∈ I))
  (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R))

private abbrev base := Spec (CommRingCat.of R)
private abbrev X : Over (base (R := R)) :=
  Over.mk (actualMarkedCubicIsomorphismStructure A B A' B')
private abbrev F := cubicStableMarkedCurveFamily R A B h
private abbrev G := cubicStableMarkedCurveFamily R A' B' h'
private abbrev H := actualStableMarkedIsomorphismZariskiSheaf (F A B h) (G A' B' h')
private abbrev C := ((CommAlgCat.{0} R)ᵒᵖ)ᵒᵖ
private abbrev P := (actualAffineScalarTests R).op ⋙ yoneda.obj (X A B A' B')
private abbrev Q := (actualAffineScalarTests R).op ⋙ (H A B A' B' h h').obj

private def overPointSubtypeEquiv {Y Z : Over (base (R := R))} :
    (Y ⟶ Z) ≃ {f : Y.left ⟶ Z.left // f ≫ Z.hom = Y.hom} where
  toFun f := ⟨f.left, Over.w f⟩
  invFun f := Over.homMk f.val f.prop
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The true affine points of the actual diagonal scheme are exactly the original stable arrows. -/
def actualStableShortCubicDiagonal_affineEquiv (U : C (R := R)) :
    (P A B A' B').obj U ≃ (Q A B A' B' h h').obj U := by
  let S := U.unop.unop
  have k₂ : IsUnit (2 : S) := by
    simpa only [map_ofNat] using h₂.map (algebraMap R S)
  have k₃ : IsUnit (3 : S) := by
    simpa only [map_ofNat] using h₃.map (algebraMap R S)
  exact overPointSubtypeEquiv.trans
    (actualStableShortCubicIsomorphismScheme_affinePoints A B A' B' h h' k₂ k₃)

set_option maxHeartbeats 1000000 in
-- The comparison identifies both the stable-family groupoid and its actual Cartesian arrows.
/-- Scalar extension of the actual isomorphism scheme points agrees with restriction of the
original stable isomorphism sheaf on the same affine tests. -/
theorem actualStableShortCubicDiagonal_affineEquiv_naturality
    {U V : C (R := R)} (f : U ⟶ V) (s : (P A B A' B').obj U) :
    actualStableShortCubicDiagonal_affineEquiv A B A' B' h h' h₂ h₃ V
        ((P A B A' B').map f s) =
      (Q A B A' B' h h').map f
        (actualStableShortCubicDiagonal_affineEquiv A B A' B' h h' h₂ h₃ U s) := by
  let S := U.unop.unop
  let T := V.unop.unop
  let g : S →ₐ[R] T := f.unop.unop.hom
  let F₀ := F A B h
  let G₀ := G A' B' h'
  let p := overPointSubtypeEquiv s
  have s₂ : IsUnit (2 : S) := by
    simpa only [map_ofNat] using h₂.map (algebraMap R S)
  have s₃ : IsUnit (3 : S) := by
    simpa only [map_ofNat] using h₃.map (algebraMap R S)
  have t₂ : IsUnit (2 : T) := by
    simpa only [map_ofNat] using h₂.map (algebraMap R T)
  have t₃ : IsUnit (3 : T) := by
    simpa only [map_ofNat] using h₃.map (algebraMap R T)
  have hp : overPointSubtypeEquiv ((P A B A' B').map f s) =
      actualMarkedCubicIsomorphismScheme_pointScalarChange A B A' B' g p := by
    apply Subtype.ext
    rfl
  let a := actualMarkedCubicIsomorphismScheme_points A B A' B' s₂ s₃ p
  let E := actualStableShortCubicCartesianIso (U := S) A B h
  let E' := actualStableShortCubicCartesianIso (U := S) A' B' h'
  let j := Spec.algebraMap R S
  let k := Spec.map (CommRingCat.ofHom g.toRingHom)
  let l := Spec.algebraMap R T
  let w : cartesianStableFamily F₀ j ⟶ cartesianStableFamily G₀ j :=
    E.symm.trans (a.trans E')
  have hk : k ≫ j = l := actualSpecMap_algHom_over g
  change (actualStableShortCubicCartesianIso (U := T) A B h).symm.trans
      ((actualMarkedCubicIsomorphismScheme_points A B A' B' t₂ t₃
        (overPointSubtypeEquiv ((P A B A' B').map f s))).trans
          (actualStableShortCubicCartesianIso (U := T) A' B' h')) =
    (actualStableMarkedIsomorphismZariskiSheaf F₀ G₀).obj.map
      (Over.homMk k hk : Over.mk l ⟶ Over.mk j).op w
  rw [hp, ← actualMarkedCubicIsomorphismScheme_points_naturality A B A' B' g p s₂ s₃ t₂ t₃,
    actualStableMarkedIsomorphismZariskiSheaf_map_over F₀ G₀ j k l hk w]
  have hg : g.toRingHom.comp (algebraMap R S) = algebraMap R T :=
    RingHom.ext g.commutes
  let dF := (cartesianStableFamilyComposition j k).app F₀ ≪≫
    eqToIso (congrArg (cartesianStableFamily F₀) hk)
  let dG := (cartesianStableFamilyComposition j k).app G₀ ≪≫
    eqToIso (congrArg (cartesianStableFamily G₀) hk)
  let c := originalMarkedCubicIsoCongr (g.commutes A) (g.commutes B) (g.commutes A')
    (g.commutes B') (markedCubicIsoScalarChangeOfHom g.toRingHom a)
  have he : (actualStableShortCubicCartesianIso (U := T) A B h).symm.trans
      (c.trans (actualStableShortCubicCartesianIso (U := T) A' B' h')) =
      dF.inv ≫ (cartesianStableFamilyFunctor k).map w ≫ dG.hom :=
    actualStableShortCubicCartesianArrow_naturality_of_ringHom A B A' B' h h' g.toRingHom hg a
  exact he.trans (Category.assoc (eqToHom (congrArg (cartesianStableFamily F₀) hk).symm)
    ((cartesianStableFamilyComposition j k).inv.app F₀) _)

/-- The original diagonal of the two short families is represented on every test scheme over
the common affine base by the actual isomorphism scheme. -/
def actualStableShortCubicDiagonal_representable :
    (H A B A' B' h h').obj.RepresentableBy (X A B A' B') := by
  apply actualSchemeSliceRepresentable_of_scalarTests R (X A B A' B') (H A B A' B' h h')
  refine NatIso.ofComponents
    (fun U => (actualStableShortCubicDiagonal_affineEquiv A B A' B' h h' h₂ h₃ U).toIso) ?_
  intro U V f
  ext s
  exact actualStableShortCubicDiagonal_affineEquiv_naturality A B A' B' h h' h₂ h₃ f s

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
