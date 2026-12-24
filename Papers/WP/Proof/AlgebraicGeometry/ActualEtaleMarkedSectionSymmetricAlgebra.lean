import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleMarkedSectionIdeal
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedSymmetricFlatChange
import Mathlib.RingTheory.Flat.Localization

/-! The actual section on an étale marked chart has the same intrinsic symmetric algebra as the pulled-back original marked model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance etaleChartOriginalRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev D := Module.Dual (A u v) (MarkedNodeIdeal u v)

/-- On an actual affine neighbourhood of the entire section, the original symmetric algebra
pulls back to the symmetric algebra of the dual of the true étale chart marking ideal.
The map on every degree-one section has the literal original evaluation pairing. -/
theorem actualEtaleMarkedSection_symAlgebra
    {S : Type} [CommRing S] [Algebra B S] [IsNoetherianRing S]
    (p : S →ₐ[B] B) (j : A u v →ₐ[B] S) (hj : j.toRingHom.Etale)
    (hMark : p.comp j = originalMark u v) :
    ∃ d : S, p d = 1 ∧ let T := Localization.Away d
      letI : Algebra (A u v) T := ((algebraMap S T).comp j.toRingHom).toAlgebra
      ∃ q : T →ₐ[B] B, (∀ s, q (algebraMap S T s) = p s) ∧
        ∃ h : RingHom.ker q.toRingHom = extendedMarkedNodeIdeal u v T,
          ∃ (E : T ⊗[A u v] D u v ≃ₗ[T] Module.Dual T (RingHom.ker q.toRingHom))
            (G : T ⊗[A u v] SymmetricAlgebra (A u v) (D u v) ≃ₐ[T]
              SymmetricAlgebra T (Module.Dual T (RingHom.ker q.toRingHom))),
            (∀ (t : T) (F : D u v) (z : MarkedNodeIdeal u v),
              E (t ⊗ₜ[A u v] F) ⟨algebraMap (A u v) T z.val,
                h.symm ▸ Ideal.mem_map_of_mem (algebraMap (A u v) T) z.property⟩ =
                t * algebraMap (A u v) T (F z)) ∧
            ∀ (t : T) (F : D u v),
              G (t ⊗ₜ[A u v] SymmetricAlgebra.ι (A u v) (D u v) F) =
                SymmetricAlgebra.ι T _ (E (t ⊗ₜ[A u v] F)) := by
  let aS := j.toRingHom.toAlgebra
  let : Algebra (A u v) S := aS
  let : SMul (A u v) S := aS.toSMul
  let : Module (A u v) S := aS.toModule
  let : Algebra.Etale (A u v) S := hj
  have hJ : j.toRingHom.FormallyEtale := show FormallyEtale (A u v) S from inferInstance
  obtain ⟨d, hd, q, hq, hKer⟩ :=
    relativeEtaleMarkedSectionIdeal_onPrincipalOpen (originalMark u v) p j hJ hMark
  let T := Localization.Away d
  let aT := ((algebraMap S T).comp j.toRingHom).toAlgebra
  let : Algebra (A u v) T := aT
  let : SMul (A u v) T := aT.toSMul
  let : Module (A u v) T := aT.toModule
  let : SMul S T := (inferInstance : Algebra S T).toSMul
  let : Module S T := (inferInstance : Algebra S T).toModule
  let : IsScalarTower (A u v) S T := IsScalarTower.of_algebraMap_eq
    (R := A u v) (S := S) (A := T) fun _ => rfl
  let : Module.Flat S T := IsLocalization.flat T (Submonoid.powers d)
  let hFlat : Module.Flat (A u v) T := Module.Flat.trans (A u v) S T
  have h : RingHom.ker q.toRingHom = extendedMarkedNodeIdeal u v T := hKer
  let J := extendedMarkedNodeIdeal u v T
  let K := RingHom.ker q.toRingHom
  let e : J ≃ₗ[T] K := LinearEquiv.ofEq _ _ h.symm
  let eD : Module.Dual T J ≃ₗ[T] Module.Dual T K :=
    LinearEquiv.arrowCongr e (LinearEquiv.refl T T)
  let E₀ := @markedNodeDualFlatExtensionEquiv B _ u v T _ aT hFlat
  let E := E₀.trans eD
  let G := symmetricAlgebraScalarChange E
  refine ⟨d, hd, q, hq, h, E, G, ?_, symmetricAlgebraScalarChange_tmul_ι E⟩
  intro t F z
  change E₀ (t ⊗ₜ[A u v] F)
    (e.symm ⟨_, _⟩) = _
  rw [show e.symm ⟨algebraMap (A u v) T z.val, _⟩ = extendedMarkedNodeIdealGenerator u v T z from rfl]
  exact @markedNodeDualFlatExtensionEquiv_tmul B _ u v T _ aT hFlat t F z

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
