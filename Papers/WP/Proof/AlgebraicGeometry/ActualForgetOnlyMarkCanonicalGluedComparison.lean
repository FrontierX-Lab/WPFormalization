import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalAffineComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalAffineContraction

/-! The canonical contraction glued over the original base retains all three invariants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h

set_option maxRecDepth 4800 in
set_option maxHeartbeats 6200000 in
-- An affine open around the given field point gives the actual Cartesian fibre of the glued image.
/-- The comparison holds on the geometric fibres of the original glued image,
including the genus and all normalized branch comparisons. -/
theorem actualForgetOnlyMarkCanonicalGlued_geometricComparison
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (y : Spec (CommRingCat.of K) ⟶ S) :
    ActualUnmarkedFibreComparison (pullback.snd F.prestable.projection y)
      (pullback.snd (q s F h) y) := by
  let k := IsLocalRing.closedPoint K
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (y k))
  let i : S.affineOpens := ⟨U, hU⟩
  let a := stableAffineOpenBase i
  have hRange : Set.range y ⊆ Set.range a := by
    let : Subsingleton ↥(Spec (CommRingCat.of K)) :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
    rintro _ ⟨z, rfl⟩
    rw [show z = k from Subsingleton.elim _ _]
    change y k ∈ Set.range i.property.fromSpec
    rw [i.property.range_fromSpec]
    exact hx
  let w := IsOpenImmersion.lift a y hRange
  have hw : w ≫ a = y := IsOpenImmersion.lift_fac _ _ _
  let _ : IsNoetherianRing Γ(S, i.val) := IsLocallyNoetherian.component_noetherian i
  let _ : Algebra ℂ Γ(S, i.val) := (openGroundConstants s i.val).hom.toAlgebra
  let J := stableFamilyAffineOpen F i
  let D := actualStableCanonicalFiniteFrames_arbitraryBase J
  intro U₀ T₀ _ _ _ _ r₀ t₀ _ _ _ i₀ j₀ hi hj hr hU hT m₀ n₀ d₀ d₁
  exact actualUnmarkedFibreComparison_of_baseChange
    (IsPullback.of_hasPullback F.prestable.projection a)
    (actualForgetOnlyMarkCanonicalAffineGlued_cartesian s F h i) hw
    (actualForgetOnlyMarkCanonicalAffineImage_geometricComparison J D h K w)
    r₀ t₀ i₀ j₀ hi hj hr hU hT d₀ d₁

end WP.AlgebraicGeometry.MarkedCurves
