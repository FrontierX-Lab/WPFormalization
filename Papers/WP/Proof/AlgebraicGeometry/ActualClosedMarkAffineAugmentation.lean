import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkLineCover

/-! Descent of the actual marking line from an affine chart pointed by the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X]
  (j : Y ⟶ X) [IsClosedImmersion j] (U : X.affineOpens)

private abbrev A := Γ(X, U.val)
private abbrev I := j.ker.ideal U

/-- An affine chart with its genuine augmentation and a point above the original
mark yields a trivialization on an original affine neighbourhood. -/
theorem actualClosedMarkLine_neighbourhoodOfAffineAugmentation
    {T B : Type} [CommRing T] [CommRing B]
    (a : A U →+* T) (b : T →+* B) (ha : a.Flat) (hb : RingHom.ker b = (I j U).map a)
    (t : Spec (CommRingCat.of B)) (y : Y) (hy : j y ∈ U.val)
    (he : U.property.fromSpec (Spec.map (CommRingCat.ofHom (b.comp a)) t) = j y)
    (e : IdealDualCoefficientCokernel ((I j U).map a) ≃ₗ[T ⧸ (I j U).map a] T ⧸ (I j U).map a) :
    ∃ V : X.affineOpens, V ≤ U ∧ j y ∈ V.val ∧
      Nonempty (IdealDualCoefficientCokernel (I j V) ≃ₗ[A V ⧸ I j V] A V ⧸ I j V) := by
  let : Algebra (A U) T := a.toAlgebra
  let : Module.Flat (A U) T := ha
  have hKer : ∀ x ∈ (I j U).map a, b x = 0 := fun x hx =>
    RingHom.mem_ker.mp (show x ∈ RingHom.ker b by rwa [hb])
  let h := Ideal.Quotient.lift ((I j U).map a) b hKer
  let z := (actualClosedMarkAffineQuotientIso j U).hom ⟨y, hy⟩
  let p := Ideal.Quotient.mk (I j U)
  let w := idealDualClosedMarkBaseMap (S := T) (I j U)
  let q := PrimeSpectrum.comap h t
  have hc : h.comp (w.comp p) = b.comp a := by
    ext x
    change h (Ideal.Quotient.mk ((I j U).map a) (a x)) = b (a x)
    rfl
  have hz := congrArg (fun f : (j ⁻¹ᵁ U.val).toScheme ⟶ X => f ⟨y, hy⟩)
    (actualClosedMarkAffineQuotientIso_original j U)
  change U.property.fromSpec (Spec.map (CommRingCat.ofHom p) z) = j y at hz
  have hq : PrimeSpectrum.comap w q = z := by
    apply PrimeSpectrum.comap_injective_of_surjective p Ideal.Quotient.mk_surjective
    apply U.property.fromSpec.isOpenEmbedding.injective
    change U.property.fromSpec (PrimeSpectrum.comap p (PrimeSpectrum.comap w (PrimeSpectrum.comap h t))) =
      U.property.fromSpec (Spec.map (CommRingCat.ofHom p) z)
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hc, hz]
    exact he
  exact actualClosedMarkLine_neighbourhoodOfFlatChart j U y hy q hq e

end WP.AlgebraicGeometry.MarkedCurves
