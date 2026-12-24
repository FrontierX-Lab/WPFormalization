import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionQuadratic

/-! Every nonempty open affine of a smooth integral curve over an algebraically closed field
has Dedekind coordinate ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open IsLocalRing

variable {K D : Type} [Field K] [IsAlgClosed K] [CommRing D]

theorem smooth_affine_normal [Algebra K D] [Algebra.FiniteType K D] [IsDomain D]
    (h : ∀ z, SmoothAt (Spec.algebraMap K D) z) : IsIntegrallyClosed D := by
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing K D
  apply IsIntegrallyClosed.of_localization_maximal
  intro m _ hm
  let _ := Ideal.Quotient.field m
  have : Module.Finite K (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  let f : (D ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  let v := f.comp (Ideal.Quotient.mkₐ K m)
  have he : RingHom.ker v.toRingHom = m := by
    ext x
    change f (Ideal.Quotient.mk m x) = 0 ↔ x ∈ m
    rw [map_eq_zero_iff f f.injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hP : ∀ (P : Ideal D) [P.IsPrime], P = RingHom.ker v.toRingHom →
      (maximalIdeal (Localization.AtPrime P)).IsPrincipal := by
    intro P hP hp
    subst P
    obtain ⟨g, hg, _⟩ := actualSmoothFieldMark_regularAtPrime v (h _)
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker v.toRingHom) _]
    exact ⟨g, hg⟩
  have : IsDedekindDomain (Localization.AtPrime m) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime m)).out 5 3).mp
      (hP m he.symm)
  infer_instance

theorem open_curve_dedekind {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (hs : ∀ z, SmoothAt q z) (hd : topologicalKrullDim X ≤ 1)
    (w : Spec (CommRingCat.of D) ⟶ X) [IsOpenImmersion w]
    [Nonempty ↥(Spec (CommRingCat.of D))] : IsDedekindDomain D := by
  let _ := (Spec.preimage (w ≫ q)).hom.toAlgebra
  have he : Spec.algebraMap K D = w ≫ q := Spec.map_preimage _
  have : LocallyOfFiniteType (Spec.algebraMap K D) := by rw [he]; infer_instance
  have : Algebra.FiniteType K D :=
    RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff
      (P := @LocallyOfFiniteType)).mp (show LocallyOfFiniteType (Spec.algebraMap K D)
        from inferInstance))
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing K D
  have : IsDomain D := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion w)
  have : Ring.KrullDimLE 1 D := by
    rw [Ring.krullDimLE_iff, Nat.cast_one, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim D]
    change topologicalKrullDim ↥(Spec (CommRingCat.of D)) ≤ 1
    rw [IsHomeomorph.topologicalKrullDim_eq _ w.isEmbedding.toHomeomorph.isHomeomorph]
    exact (topologicalKrullDim_subspace_le X (Set.range w)).trans hd
  have : Ring.DimensionLEOne D := ⟨fun {_} h₁ h₂ => h₂.isMaximal_of_ne_bot h₁⟩
  have : IsIntegrallyClosed D := smooth_affine_normal (K := K) (fun z => by
    rw [he]
    exact actualSmoothAt_etaleLift q w (hs (w z)))
  exact (isDedekindDomain_iff D (FractionRing D)).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} => (isIntegrallyClosed_iff _).mp inferInstance⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
