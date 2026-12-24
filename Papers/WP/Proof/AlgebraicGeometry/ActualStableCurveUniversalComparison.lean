import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalSmoothLift

/-! A single comparison of total spaces over the original curve suffices for
the categorical lifting condition. The comparison itself is then unique. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g : ℕ} (h : 2 < 2 * g) (Y : M g 0) (X : markedOverCurve h Y)

/-- The original map to the fixed unmarked curve, before any base change. -/
def retainedContraction : X.left.family.prestable.curve ⟶ Y.family.prestable.curve :=
  (forgetContraction h).app X.left ≫ X.hom.totalMap

theorem retainedContraction_mark :
    X.left.family.prestable.marks 0 ≫ retainedContraction h Y X = retainedTest h Y X := by
  rw [retainedContraction, ← Category.assoc]
  rfl

theorem retainedContraction_naturality {Z : markedOverCurve h Y} (a : X ⟶ Z) :
    a.left.totalMap ≫ retainedContraction h Y Z = retainedContraction h Y X := by
  have he : ((forgetPoint h).map a.left).totalMap ≫ Z.hom.totalMap = X.hom.totalMap :=
    congrArg Arrow.totalMap (CostructuredArrow.w a)
  have hn : a.left.totalMap ≫ (forgetContraction h).app Z.left =
      (forgetContraction h).app X.left ≫ ((forgetPoint h).map a.left).totalMap :=
    (forgetContraction h).naturality a.left
  rw [retainedContraction, retainedContraction, ← Category.assoc, hn, Category.assoc, he]

/-- A map of marked families commuting with the original contractions
automatically gives an arrow in the fibre over the fixed family. -/
theorem retainedContraction_commutes {Z : markedOverCurve h Y} (a : X.left ⟶ Z.left)
    (hb : a.baseMap ≫ Z.hom.baseMap = X.hom.baseMap)
    (hc : a.totalMap ≫ retainedContraction h Y Z = retainedContraction h Y X) :
    (forgetPoint h).map a ≫ Z.hom = X.hom := by
  apply Arrow.ext hb
  have hn : a.totalMap ≫ (forgetContraction h).app Z.left =
      (forgetContraction h).app X.left ≫ ((forgetPoint h).map a).totalMap :=
    (forgetContraction h).naturality a
  rw [retainedContraction, retainedContraction, ← Category.assoc, hn, Category.assoc] at hc
  let c := (forgetContraction h).app X.left
  have H := actualForgetOnlyMarkCanonicalGlued_existsUnique_desc X.left.ground X.left.family h
    (c ≫ X.hom.totalMap) (fun _ _ e => congrArg X.hom.totalMap e)
  exact H.unique hc rfl

variable [Y.base.IsSeparated]

private abbrev D := diagonalExpansion h Y
private abbrev t := retainedTest h Y X
private abbrev q := (D h Y).left.family.prestable.projection
private abbrev r := pullback.fst (q h Y) (t h Y X)

private theorem test_base :
    t h Y X ≫ (D h Y).hom.baseMap = X.hom.baseMap := by
  have hp : (D h Y).hom.baseMap = Y.family.prestable.projection := by
    have he := retainedTest_over h Y (D h Y)
    have hi : retainedTest h Y (D h Y) = 𝟙 Y.family.prestable.curve := diagonalExpansion_test h Y
    rw [hi] at he
    exact he.symm.trans (Category.id_comp _)
  rw [hp]
  exact retainedTest_over h Y X

private theorem test_ground : t h Y X ≫ (D h Y).left.ground = X.left.ground := by
  have he : (D h Y).hom.baseMap ≫ Y.ground = (D h Y).left.ground := (D h Y).hom.ground_eq
  rw [← he, ← Category.assoc, test_base]
  exact X.hom.ground_eq

private theorem comparisonLift
    (e : X.left.family ⟶ cartesianStableFamily (D h Y).left.family (t h Y X))
      (he : e.iso.hom ≫ r h Y X ≫ retainedContraction h Y (D h Y) = retainedContraction h Y X) :
    ∃ k : X ⟶ D h Y, k.left =
      ((arrowEquiv (D h Y).left X.left (t h Y X) (test_ground h Y X)).symm e).val := by
  let E := arrowEquiv (D h Y).left X.left (t h Y X) (test_ground h Y X)
  let u := E.symm e
  have hu : e.iso.hom ≫ r h Y X = u.val.totalMap := by
    have h' : (E u).iso.hom ≫ r h Y X = u.val.totalMap :=
      arrowEquiv_total (D h Y).left X.left (t h Y X) (test_ground h Y X) u
    rw [show E u = e from E.apply_symm_apply _] at h'
    exact h'
  rw [← Category.assoc, hu] at he
  exact ⟨CostructuredArrow.homMk u.val (retainedContraction_commutes h Y X u.val
    (by rw [u.property]; exact test_base h Y X) he), rfl⟩

/-- One marked isomorphism to the standard pullback, compatible with the
maps to the fixed curve, is necessary and sufficient for membership. -/
theorem diagonalExpansionImage_iff_comparison :
    diagonalExpansionImage h Y X ↔
      ∃ e : X.left.family ⟶ cartesianStableFamily (D h Y).left.family (t h Y X),
        e.iso.hom ≫ r h Y X ≫ retainedContraction h Y (D h Y) =
          retainedContraction h Y X := by
  let E := arrowEquiv (D h Y).left X.left (t h Y X) (test_ground h Y X)
  constructor
  · rintro ⟨a⟩
    let u := (⟨a.left, diagonalExpansion_base h Y a⟩ :
      {a : X.left ⟶ (D h Y).left // a.baseMap = t h Y X})
    have hu : (E u).iso.hom ≫ r h Y X = a.left.totalMap :=
      arrowEquiv_total (D h Y).left X.left (t h Y X) (test_ground h Y X) u
    refine ⟨E u, ?_⟩
    rw [← Category.assoc, hu, retainedContraction_naturality]
  · rintro ⟨e, he⟩
    obtain ⟨k, _⟩ := comparisonLift h Y X e he
    exact ⟨k⟩

/-- Any two candidate marked comparisons agreeing on the original contraction
are already equal, including on nilpotent directions. -/
theorem diagonalExpansion_comparison_unique
    (a b : X.left.family ⟶ cartesianStableFamily (D h Y).left.family (t h Y X))
    (ha : a.iso.hom ≫ r h Y X ≫ retainedContraction h Y (D h Y) = retainedContraction h Y X)
    (hb : b.iso.hom ≫ r h Y X ≫ retainedContraction h Y (D h Y) = retainedContraction h Y X) :
    a = b := by
  let E := arrowEquiv (D h Y).left X.left (t h Y X) (test_ground h Y X)
  apply E.symm.injective
  apply Subtype.ext
  obtain ⟨u, hu⟩ := comparisonLift h Y X a ha
  obtain ⟨v, hv⟩ := comparisonLift h Y X b hb
  rw [← hu, ← hv, diagonalExpansion_unique h Y u v]

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
