import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkAffineCartesianRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableAffineOpenBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalAffineDiagram

/-! The induced arrow between the two contracted charts exists and is unique.
Its square over the two bases is Cartesian even without flatness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)
    (y : T ⟶ S) {i : T.affineOpens} {j : S.affineOpens} (w : i.val ≤ y ⁻¹ᵁ j.val)

private abbrev B := cartesianStableFamily F y
private abbrev W {V : Scheme.{0}} [IsLocallyNoetherian V] (G : StableMarkedCurveFamily V g 1)
    (k : V.affineOpens) :=
  letI : IsNoetherianRing Γ(V, k.val) := IsLocallyNoetherian.component_noetherian k
  actualStableCanonicalFiniteFrames_arbitraryBase (stableFamilyAffineOpen G k)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7600000 in
-- Identify the marked isomorphism and the two image maps on the actual curves.
/-- A pair of affine charts of different locally Noetherian bases gives a unique
Cartesian comparison of canonical images along the given map of bases. -/
theorem actualForgetOnlyMarkCartesianAffineCharts :
    ∃! t : (actualForgetOnlyMarkCanonicalAffineDiagram (y ≫ s) (B F y) h).obj i ⟶
        (actualForgetOnlyMarkCanonicalAffineDiagram s F h).obj j,
      IsPullback t (actualForgetOnlyMarkCanonicalAffineProjection (B F y) i)
        (actualForgetOnlyMarkCanonicalAffineProjection F j) (Spec.map (y.appLE j.val i.val w)) ∧
      actualForgetOnlyMarkCanonicalAffineComparison (y ≫ s) (B F y) h i ≫ t =
        actualStableAffineChange F y w ≫ actualForgetOnlyMarkCanonicalAffineComparison s F h j := by
  let _ : IsNoetherianRing Γ(T, i.val) := IsLocallyNoetherian.component_noetherian i
  let _ : IsNoetherianRing Γ(S, j.val) := IsLocallyNoetherian.component_noetherian j
  let _ : Algebra Γ(S, j.val) Γ(T, i.val) := (y.appLE j.val i.val w).hom.toAlgebra
  let _ : Algebra ℂ Γ(S, j.val) := (openGroundConstants s j.val).hom.toAlgebra
  let _ : Algebra ℂ Γ(T, i.val) := (openGroundConstants (y ≫ s) i.val).hom.toAlgebra
  let a := actualStableAffineChange_marked F y w
  obtain ⟨t, ht, he⟩ := actualForgetOnlyMarkCanonicalImage_arbitraryBaseChangeOfMarkedIso
    (stableFamilyAffineOpen F j) (W F j) (stableFamilyAffineOpen (B F y) i) (W (B F y) i) a h
  let c := actualForgetOnlyMarkCanonicalAffineComparison (y ≫ s) (B F y) h i
  let d := actualForgetOnlyMarkCanonicalAffineComparison s F h j
  have e : c ≫ t = actualStableAffineChange F y w ≫ d :=
    he.trans (congrArg (· ≫ d) (actualStableAffineChange_cartesian F y w).isoPullback_hom_fst)
  let _ : Epi c := actualForgetOnlyMarkCanonicalAffineComparison_epi (y ≫ s) (B F y) h i
  exact ⟨t, ⟨ht, e⟩, fun b hb => (cancel_epi c).mp (hb.2.trans e.symm)⟩

end WP.AlgebraicGeometry.MarkedCurves
