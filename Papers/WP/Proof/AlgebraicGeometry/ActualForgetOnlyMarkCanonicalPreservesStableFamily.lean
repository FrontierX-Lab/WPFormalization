import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalPreservesStableAffineFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalAffineContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatPreimmersionDetectsIso

/-! The canonical comparison on the unmarked stable locus, over a variable base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev c := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev p := F.prestable.projection
private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev noMarks {T Y : Scheme.{0}} (_ : Y ⟶ T) : Fin 0 → (T ⟶ Y) := Fin.elim0

set_option maxRecDepth 5800 in
set_option maxHeartbeats 8200000 in
-- The maps to the glued target are the original affine contractions on each affine chart.
/-- The comparison with the glued canonical image is itself an isomorphism
when every geometric fibre remains stable without the section. -/
theorem actualForgetOnlyMarkCanonicalGlued_isIso_of_unmarkedStable
    (hFin : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : Spec (CommRingCat.of K) ⟶ S),
      let r := pullback.snd (p F) f
      Finite (MarkedFamilyIso r r (noMarks r) (noMarks r))) : IsIso (c s F h) := by
  let _ : IsProper (c s F h) :=
    (actualForgetOnlyMarkCanonicalAffineGluedComparison_properSurjective s F h).1
  apply actualIsIso_of_flatPreimmersionTests (c s F h) (p F) (q s F h)
    (actualForgetOnlyMarkCanonicalAffineGluedComparison_over s F h) (c s F h).isClosedMap
  intro x
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let i : S.affineOpens := ⟨U, hU⟩
  let a := stableAffineOpenBase i
  have hr : x ∈ Set.range a := by
    change x ∈ Set.range i.property.fromSpec
    rw [i.property.range_fromSpec]
    exact hx
  let _ : IsNoetherianRing Γ(S, i.val) := IsLocallyNoetherian.component_noetherian i
  let _ : Algebra ℂ Γ(S, i.val) := (openGroundConstants s i.val).hom.toAlgebra
  let B := stableFamilyAffineOpen F i
  let D := actualStableCanonicalFiniteFrames_arbitraryBase B
  let d := actualForgetOnlyMarkCanonicalAffineComparison s F h i
  have hd : IsIso d := by
    refine actualForgetOnlyMarkCanonicalImage_isIso_of_unmarkedStableAffine B D h ?_
    intro K _ _ f
    let r := pullback.snd (pullback.snd (p F) a) f
    let t := pullback.snd (p F) (f ≫ a)
    let e : MarkedFamilyIso r t (noMarks r) (noMarks t) :=
      ⟨iteratedPullbackIso (p F) a f, iteratedPullbackIso_snd _ _ _, fun j => Fin.elim0 j⟩
    let _ : Finite (MarkedFamilyIso t t (noMarks t) (noMarks t)) := hFin K (f ≫ a)
    exact Finite.of_injective e.automorphismEquiv e.automorphismEquiv.injective
  refine ⟨_, a, inferInstance, inferInstance, hr, _, pullback.fst (p F) a,
    pullback.snd (p F) a, IsPullback.of_hasPullback _ _, ?_⟩
  apply (actualForgetOnlyMarkCanonicalAffineGlued_cartesian s F h i).of_iso'
    (asIso d) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · exact (actualForgetOnlyMarkCanonicalAffineGluedComparison_chart s F h i).symm.trans
      (Category.comp_id _).symm
  · exact (actualForgetOnlyMarkCanonicalAffineComparison_properties s F h i).2.2.trans
      (Category.comp_id _).symm
  · simp
  · simp [a, stableAffineOpenBase]

end WP.AlgebraicGeometry.MarkedCurves
