import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkAffineLift
import Papers.WP.Proof.AlgebraicGeometry.IdealDualMarkingLinePrincipalChart

/-! Recovering an original affine marking line from a flat chart through its actual point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X]
  (j : Y ⟶ X) [IsClosedImmersion j] (U : X.affineOpens)

private abbrev A := Γ(X, U.val)
private abbrev I := j.ker.ideal U
private abbrev Q := IdealDualCoefficientCokernel (I j U)

private def chartBasicOpen (r : A U) : X.affineOpens :=
  ⟨X.basicOpen r, U.property.basicOpen r⟩

omit [IsClosedImmersion j] in
private def markLineOfPrincipalOpen (r : A U)
    (e : LocalizedModule.Away (Ideal.Quotient.mk (I j U) r) (Q j U) ≃ₗ[
      Localization.Away (Ideal.Quotient.mk (I j U) r)] Localization.Away (Ideal.Quotient.mk (I j U) r)) :
    IdealDualCoefficientCokernel (I j (chartBasicOpen U r)) ≃ₗ[
      A (chartBasicOpen U r) ⧸ I j (chartBasicOpen U r)] A (chartBasicOpen U r) ⧸ I j (chartBasicOpen U r) := by
  let V := chartBasicOpen U r
  let h : V.val ≤ U.val := X.basicOpen_le r
  let a : A U ⟶ A V := X.presheaf.map (homOfLE h).op
  let : Algebra (A U) (A V) := a.hom.toAlgebra
  let : IsLocalization.Away r (A V) := U.property.isLocalization_basicOpen r
  let : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  let : Module.FinitePresentation (A U) (I j U) := Module.finitePresentation_of_finite _ _
  have hI : (I j U).map (algebraMap (A U) (A V)) = I j V := j.ker.map_ideal h
  change IdealDualCoefficientCokernel (I j V) ≃ₗ[A V ⧸ I j V] A V ⧸ I j V
  rw [← hI]
  exact idealDualCanonicalLine_principalChart (S := A V) (I j U) r e

/-- If a genuine flat affine chart through the original closed marked point
has its actual quotient line, an affine neighbourhood on the original curve
already has a trivialization of the original marking cokernel. -/
theorem actualClosedMarkLine_neighbourhoodOfFlatChart
    {S : Type} [CommRing S] [Algebra (A U) S] [Module.Flat (A U) S]
    (y : Y) (hy : j y ∈ U.val)
    (q : PrimeSpectrum (S ⧸ (I j U).map (algebraMap (A U) S)))
    (hq : PrimeSpectrum.comap (idealDualClosedMarkBaseMap (S := S) (I j U)) q =
      (actualClosedMarkAffineQuotientIso j U).hom ⟨y, hy⟩)
    (e : IdealDualCoefficientCokernel ((I j U).map (algebraMap (A U) S)) ≃ₗ[
      S ⧸ (I j U).map (algebraMap (A U) S)] S ⧸ (I j U).map (algebraMap (A U) S)) :
    ∃ V : X.affineOpens, V ≤ U ∧ j y ∈ V.val ∧
      Nonempty (IdealDualCoefficientCokernel (I j V) ≃ₗ[A V ⧸ I j V] A V ⧸ I j V) := by
  let : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨d, hd, ⟨ed⟩⟩ := idealDualMarkingLine_spreadsOfFlatChart (I j U) q e
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
  let V := chartBasicOpen U r
  refine ⟨V, X.basicOpen_le r, ?_, ⟨markLineOfPrincipalOpen j U r ed⟩⟩
  let z := (actualClosedMarkAffineQuotientIso j U).hom ⟨y, hy⟩
  have h := congrArg (fun f : (j ⁻¹ᵁ U.val).toScheme ⟶ X => f ⟨y, hy⟩)
    (actualClosedMarkAffineQuotientIso_original j U)
  change U.property.fromSpec (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I j U))) z) = j y at h
  rw [← h]
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I j U))) z ∈ U.property.fromSpec ⁻¹ᵁ X.basicOpen r
  rw [U.property.fromSpec_preimage_basicOpen]
  change Ideal.Quotient.mk (I j U) r ∉ (z : PrimeSpectrum (A U ⧸ I j U)).asIdeal
  change Ideal.Quotient.mk (I j U) r ∉ (PrimeSpectrum.comap (idealDualClosedMarkBaseMap (S := S) (I j U)) q).asIdeal at hd
  rw [hq] at hd
  exact hd

end WP.AlgebraicGeometry.MarkedCurves
