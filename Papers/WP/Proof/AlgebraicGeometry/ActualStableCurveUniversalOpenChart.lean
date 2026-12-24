import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalLocalLift
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStableCechTransition

/-! A comparison with the same expansion model on a test induces
an object of the diagonal expansion image on that test. -/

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

set_option maxRecDepth 5800 in
set_option maxHeartbeats 3900000 in
-- Compare the direct pullback at the retained test with the original iterated pullback.
/-- A marked identification respecting the map to the fixed total curve
suffices on every locally Noetherian test, in particular on open charts. -/
theorem diagonalExpansionImage_of_testLift
    {T : Scheme.{0}} [IsLocallyNoetherian T] (v : T ⟶ X.left.base)
    (he : ∃ e : cartesianStableFamily X.left.family v ⟶ cartesianStableFamily (A h Y X) v,
      e.iso.hom ≫ pullback.fst (q h Y X) v ≫ universalExpansionModelMap h Y X =
        pullback.fst (p h Y X) v ≫ retainedContraction h Y X) :
    diagonalExpansionImage h Y (restrictMarkedOverCurve h Y X v) := by
  let W := restrictMarkedOverCurve h Y X v
  let k := restrictMarkedOverCurveMap h Y X v
  have ht : v ≫ t h Y X = t h Y W := retainedTest_naturality h Y k
  let F := (D h Y).left.family
  let a := cartesianStableFamilyDirectToIterated F (t h Y X) v (t h Y W) ht
  obtain ⟨e,he⟩ := he
  apply (diagonalExpansionImage_iff_comparison h Y W).mpr
  refine ⟨e ≫ a.inv,?_⟩
  have hf : a.inv.iso.hom ≫ pullback.fst F.prestable.projection (t h Y W) =
      pullback.fst (q h Y X) v ≫ pullback.fst F.prestable.projection (t h Y X) :=
    cartesianStableFamilyDirectToIterated_inv_fst F (t h Y X) v (t h Y W) ht
  change (e.iso.hom ≫ a.inv.iso.hom) ≫ pullback.fst F.prestable.projection (t h Y W) ≫
    retainedContraction h Y (D h Y) = retainedContraction h Y W
  rw [Category.assoc,← Category.assoc a.inv.iso.hom,hf,Category.assoc (pullback.fst (q h Y X) v)]
  exact he.trans (retainedContraction_naturality h Y W k)

/-- Every local Noetherian test of the fixed family belongs to the
diagonal expansion image. -/
theorem diagonalExpansionImage_localTest
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (v : Spec (CommRingCat.of R) ⟶ X.left.base) :
    diagonalExpansionImage h Y (restrictMarkedOverCurve h Y X v) :=
  diagonalExpansionImage_of_testLift h Y X v (universalExpansionModel_localTest h Y X v)

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
