import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedDualProjTransport

/-! The marked Cartesian square with a chosen coefficient ring, identified
by the affine tensor comparison for the given geometric pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct IsLocalRing
attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualMarkedDualProjChange

variable {R A S D : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] [CommRing D] [Algebra R S] [Algebra S D]
    (ε : A →ₐ[R] R) (η : D →ₐ[S] S) (φ : A →+* D)
    (hφ : η.toRingHom.comp φ = (algebraMap R S).comp ε.toRingHom)
    (w : (S ⊗[R] A) ≃ₐ[S] D) (hw : ∀ a : A, w ((1 : S) ⊗ₜ[R] a) = φ a)

private abbrev I := RingHom.ker ε.toRingHom
private abbrev J := RingHom.ker η.toRingHom
private abbrev H := RingHom.ker (baseChangedAugmentation (T := S) ε).toRingHom

include hφ hw in
private theorem ideal_map :
    (H (S := S) ε).map w.toRingHom = J η := by
  have h : η.toRingHom.comp w.toRingHom = (baseChangedAugmentation (T := S) ε).toRingHom := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s a =>
      have hs : s ⊗ₜ[R] a = s • ((1 : S) ⊗ₜ[R] a) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      have hε : η (φ a) = algebraMap R S (ε a) := RingHom.congr_fun hφ a
      change η (w (s ⊗ₜ[R] a)) = baseChangedAugmentation ε (s ⊗ₜ[R] a)
      rw [hs, map_smul, map_smul, hw, hε, map_smul,
        baseChangedAugmentation_tmul, Algebra.smul_def (ε a) (1 : S), mul_one]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  unfold H
  rw [← h, ← RingHom.comap_ker, Ideal.map_comap_of_surjective w.toRingHom w.surjective]

variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)] [IsNoetherianRing D]

include hφ hw

set_option maxHeartbeats 1800000 in
-- Transport the primitive pole and quotient marking along the original tensor comparison.
/-- The pullback projection square and quotient mark on the actual target
ring, with no flatness assumption on the local ground change. -/
theorem actualAugmentationPole_chartChange
    (τ : Module.Dual A (I ε))
    (e : IdealDualCoefficientCokernel (I ε) ≃ₗ[A ⧸ I ε] A ⧸ I ε)
    (hu : IsUnit (e (idealDualCanonicalQuotient (I ε) τ)))
    (hτ : ∀ r : A, ∃ x : I ε, (1 : ResidueField R) ⊗ₜ[R] (τ x - r * x.val) ≠ 0)
    (e' : IdealDualCoefficientCokernel (J η) ≃ₗ[D ⧸ J η] D ⧸ J η)
    (hi : Function.Injective (idealDualCoefficientInclusion (J η))) :
    Nonempty (ActualMarkedDualProjChange (I ε) (J η) φ) := by
  let L := H (S := S) ε
  have hL : L.map w.toRingHom = J η := ideal_map ε η φ hφ w hw
  let eL := line_of_equiv L (J η) w.toRingEquiv hL e'
  have hiL := faithful_of_equiv L (J η) w.toRingEquiv hL hi
  obtain ⟨P⟩ := actualAugmentationPoleProj_change ε τ e hu hτ eL hiL
  let _ : IsNoetherianRing (S ⊗[R] A) := isNoetherianRing_of_ringEquiv _ w.symm.toRingEquiv
  let _ : Module.FinitePresentation (S ⊗[R] A) L := Module.finitePresentation_of_finite _ _
  have hQ : Nonempty (ActualMarkedDualProjChange L (J η) w.toRingHom) := by
    rw [← hL]
    exact of_flat L _ (RingHom.Flat.of_bijective w.bijective)
  obtain ⟨Q⟩ := hQ
  have he : w.toRingHom.comp (algebraMap A (S ⊗[R] A)) = φ := RingHom.ext hw
  rw [← he]
  exact ⟨P.comp Q eL⟩

end WP.AlgebraicGeometry.MarkedCurves
