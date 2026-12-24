import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalLocalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualUnmarkedFibreComparisonBaseChange

/-! Comparison on the canonical image over a Noetherian affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F)

private abbrev O (i : Fin D.size) := (D.opens i).val
private abbrev u (i j : Fin D.size) := (actualOpenFrameTransition (O F D) D.frame i j).val
private abbrev q := F.prestable.projection
private abbrev hu (i j : Fin D.size) := (actualOpenFrameTransition (O F D) D.frame i j).isUnit
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (q F) (hu F D)
private abbrev b := gradedProjToCoefficients (actualAffineSectionRing_grade (q F) (O F D) (u F D))
private abbrev p := (a F D).imageι ≫ b F D

set_option maxRecDepth 5200 in
set_option maxHeartbeats 7000000 in
-- The local and affine projections here use different scalar structures.
/-- Factor the given point through a maximal localization of the actual base.
Both the original marked family and its image restrict by Cartesian squares. -/
theorem actualForgetOnlyMarkCanonicalAffineImage_geometricComparison
    (h : 2 < 2 * g) (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) :
    ActualUnmarkedFibreComparison (pullback.snd (q F) y) (pullback.snd (p F D) y) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  obtain ⟨m, hm, hLess⟩ := Ideal.exists_le_maximal (RingHom.ker φ.hom) (RingHom.ker_ne_top φ.hom)
  let _ : m.IsMaximal := hm
  let A := Localization.AtPrime m
  let a := Spec.algebraMap R A
  have hUnit (x : m.primeCompl) : IsUnit (φ.hom x.val) := by
    apply isUnit_iff_ne_zero.mpr
    intro e
    exact x.property (hLess e)
  let z := Spec.map (CommRingCat.ofHom (IsLocalization.lift (S := A) hUnit))
  have hz : z ≫ a = Spec.map φ := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (IsLocalization.lift_comp hUnit)
  let _ : Algebra ℂ A := ((algebraMap R A).comp (algebraMap ℂ R)).toAlgebra
  let J := cartesianStableFamily F a
  let T := actualStableCanonicalFiniteFrames_arbitraryBase J
  obtain ⟨_, H, _⟩ := actualForgetOnlyMarkCanonicalImage_flatBaseChange F D T h
  intro U₀ T₀ _ _ _ _ r₀ t₀ _ _ _ i₀ j₀ hi hj hr hU hT m₀ n₀ d₀ d₁
  exact actualUnmarkedFibreComparison_of_baseChange
    (IsPullback.of_hasPullback (q F) a) H hz
    (actualForgetOnlyMarkCanonicalLocalImage_geometricComparison J T h K z)
    r₀ t₀ i₀ j₀ hi hj hr hU hT d₀ d₁

end WP.AlgebraicGeometry.MarkedCurves
