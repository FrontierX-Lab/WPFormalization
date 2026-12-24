import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalTestLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalFibreCriterion

/-! The diagonal expansion admits an actual comparison on every local
Noetherian base change of every original test of the fixed curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g : ℕ} (h : 2 < 2 * g) (Y : M g 0) [Y.base.IsSeparated]
    (X : markedOverCurve h Y)

private abbrev D := diagonalExpansion h Y
private abbrev t := retainedTest h Y X
private abbrev Z := restrictMarkedOverCurve h Y (D h Y) (t h Y X)
private abbrev A := universalExpansionModel h Y X
private abbrev p := X.left.family.prestable.projection
private abbrev q := (A h Y X).prestable.projection

private abbrev retained (W : markedOverCurve h Y) :=
  actualForgetOnlyMarkCanonicalAffineGlued W.left.ground W.left.family h
private abbrev qret (W : markedOverCurve h Y) :=
  actualForgetOnlyMarkCanonicalAffineGluedProjection W.left.ground W.left.family h
private abbrev point (W : markedOverCurve h Y) :=
  actualForgetOnlyMarkContractedSection W.left.ground W.left.family h

set_option maxRecDepth 6900 in
set_option maxHeartbeats 4500000 in
-- Both marked sections have the same retained test at the fixed total curve.
/-- The actual retained curves of the original family and the expansion
model are isomorphic over the same test, preserving the retained point. -/
theorem universalExpansionModel_retainedIso :
    ∃ v : retained h Y X ≅ retained h Y (Z h Y X),
      v.hom ≫ qret h Y (Z h Y X) = qret h Y X ∧
      point h Y X ≫ v.hom = point h Y (Z h Y X) ∧
      v.hom ≫ (Z h Y X).hom.totalMap = X.hom.totalMap := by
  let W := Z h Y X
  let k := restrictMarkedOverCurveMap h Y (D h Y) (t h Y X)
  have hu : 𝟙 X.left.base ≫ retainedTest h Y W = retainedTest h Y X := by
    have h' : t h Y X ≫ retainedTest h Y (D h Y) = retainedTest h Y W :=
      retainedTest_naturality h Y k
    rw [show retainedTest h Y (D h Y) = 𝟙 _ from diagonalExpansion_test h Y] at h'
    exact (Category.id_comp _).trans (h'.symm.trans (Category.comp_id (t h Y X)))
  obtain ⟨a,ha,he⟩ := retainedTest_comparison h Y X W (𝟙 _) hu
  let _ : IsIso a.val.baseMap := by
    rw [ha]
    exact inferInstanceAs (IsIso (𝟙 X.left.base))
  let _ : IsIso a.val.totalMap := a.val.square.isIso_fst_of_isIso inferInstance
  refine ⟨asIso a.val.totalMap,?_,?_,congrArg Arrow.totalMap he⟩
  · exact a.val.square.w.trans ((congrArg (_ ≫ ·) ha).trans (Category.comp_id _))
  · exact a.property.trans ((congrArg (· ≫ _) ha).trans (Category.id_comp _))

private theorem model_equation :
    retainedContraction h Y (Z h Y X) = universalExpansionModelMap h Y X :=
  (retainedContraction_naturality h Y (Z h Y X)
    (restrictMarkedOverCurveMap h Y (D h Y) (t h Y X))).symm

set_option maxRecDepth 7100 in
set_option maxHeartbeats 6400000 in
-- The target and source restrictions agree with the literal pullbacks of the corresponding families.
/-- Local comparison with the same expansion model used in the global
criterion. The equality is an equality of morphisms into the fixed curve. -/
theorem universalExpansionModel_localTest
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (y : Spec (CommRingCat.of R) ⟶ X.left.base) :
    ∃ e : cartesianStableFamily X.left.family y ⟶ cartesianStableFamily (A h Y X) y,
      e.iso.hom ≫ pullback.fst (q h Y X) y ≫ universalExpansionModelMap h Y X =
        pullback.fst (p h Y X) y ≫ retainedContraction h Y X := by
  let W := Z h Y X
  obtain ⟨v,hq,hm,hv⟩ := universalExpansionModel_retainedIso h Y X
  obtain ⟨e,he⟩ := actualForgetOnlyMarkCanonical_localTestLift
    X.left.ground W.left.ground X.left.family W.left.family h v hq hm y
  refine ⟨e,?_⟩
  have hc := congrArg (· ≫ (Z h Y X).hom.totalMap) he
  simp only [Category.assoc,hv] at hc
  rw [← model_equation]
  exact hc

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
