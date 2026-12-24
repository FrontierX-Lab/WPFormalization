import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineCommonChart
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkAffineAugmentation

/-! The actual line near an original closed mark from its common marked étale chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X]
  (σ : Y ⟶ X) [IsClosedImmersion σ] (U : X.affineOpens)

private abbrev R := Γ(X, U.val)
private abbrev I := σ.ker.ideal U

/-- The quotient line on a genuine local model descends from its common
étale affine chart to the original affine neighbourhood of the closed mark. -/
theorem actualClosedMarkLine_neighbourhoodOfCommonEtale
    {B A M S : Type} [CommRing B] [CommRing A] [CommRing M] [CommRing S]
    [Algebra B A] [Algebra B M] [Algebra B S] [IsNoetherianRing S]
    (f : R U →+* A) (hf : f.Flat)
    (p : A →ₐ[B] B) (o : M →ₐ[B] B) (q : S →ₐ[B] B)
    (j : A →ₐ[B] S) (k : M →ₐ[B] S) (hj : j.toRingHom.Etale) (hk : k.toRingHom.Etale)
    (hI : (I σ U).map f = RingHom.ker p.toRingHom) (hp : q.comp j = p) (ho : q.comp k = o)
    [Module.FinitePresentation M (RingHom.ker o.toRingHom)]
    (e : IdealDualCoefficientCokernel (RingHom.ker o.toRingHom) ≃ₗ[
      M ⧸ RingHom.ker o.toRingHom] M ⧸ RingHom.ker o.toRingHom)
    (t : Spec (CommRingCat.of B)) (y : Y) (hy : σ y ∈ U.val)
    (ht : U.property.fromSpec (Spec.map (CommRingCat.ofHom (p.toRingHom.comp f)) t) = σ y) :
    ∃ V : X.affineOpens, V ≤ U ∧ σ y ∈ V.val ∧
      Nonempty (IdealDualCoefficientCokernel (I σ V) ≃ₗ[R V ⧸ I σ V] R V ⧸ I σ V) := by
  obtain ⟨T, _, a, b, ha, hba, hb, ⟨E⟩⟩ :=
    actualMarkedLine_of_commonEtaleAffine (I σ U) f hf p o q j k hj hk hI hp ho e
  exact actualClosedMarkLine_neighbourhoodOfAffineAugmentation σ U a b ha hb t y hy (hba.symm ▸ ht) E

end WP.AlgebraicGeometry.MarkedCurves
