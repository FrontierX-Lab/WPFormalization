import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeLocalAmbientEquationFromFibre
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeLocalizedFibreCoordinateMap
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeLiftedEquationOnPrincipalOpen
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.RingHom.Surjective

/-! A genuine affine ambient immersion is an exact relative hypersurface near the original
fibre point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra IsLocalRing

namespace WP.AlgebraicGeometry

set_option maxHeartbeats 500000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The local immersion into a formally étale binary ambient ring becomes an actual principal
affine immersion with the same split fibre equation. -/
theorem relativeNodeAmbientImmersion_hasSplitFibreEquation_of_finiteKernel
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Flat R B]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [FormallyEtale (MvPolynomial (Fin 2) R) A]
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (hFG : (RingHom.ker φ.toRingHom).FG)
    (m : Ideal R) (q : Ideal B) [q.IsPrime] (hq : m.map (algebraMap R B) ≤ q) :
    let K := R ⧸ m
    let P := MvPolynomial (Fin 2) R
    let N := RelativeNodeBinaryFibreRing K
    let J := m.map (algebraMap R B)
    let p := q.comap φ.toRingHom
    ∀ (b : N →ₐ[K] (B ⧸ J)), b.toRingHom.FormallyEtale →
      (∀ i : Fin 2, Ideal.Quotient.mk J (φ (algebraMap P A (MvPolynomial.X i))) =
        b (Ideal.Quotient.mk _ (MvPolynomial.X i))) →
      ∃ d ∉ p, let T := Localization.Away d
        ∃ g : T, (RingHom.ker φ.toRingHom).map (algebraMap A T) = Ideal.span {g} ∧
          g - (algebraMap A T) (algebraMap P A (MvPolynomial.X 0) * algebraMap P A
            (MvPolynomial.X 1)) ∈
            m.map (algebraMap R T) := by
  intro K P N J p b hb hCoord
  let : p.IsPrime := Ideal.comap_isPrime _ q
  let A' := Localization.AtPrime p
  let B' := Localization.AtPrime q
  let N' := B' ⧸ m.map (algebraMap R B')
  let t : A' →+* B' := Localization.localRingHom p q φ.toRingHom rfl
  let φ' : A' →ₐ[R] B' := {
    __ := t
    commutes' := fun r => by
      change t (algebraMap R A' r) = algebraMap R B' r
      rw [IsScalarTower.algebraMap_apply R A A', IsScalarTower.algebraMap_apply R B B',
        show t (algebraMap A A' (algebraMap R A r)) =
          algebraMap B B' (φ (algebraMap R A r)) from Localization.localRingHom_to_map _ _ _ _ _,
        φ.commutes] }
  have hSurj : Function.Surjective φ' :=
    RingHom.surjective_localRingHom_of_surjective φ.toRingHom surj q
  have hp : m.map (algebraMap R A) ≤ p := by
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
    rw [show φ.toRingHom.comp (algebraMap R A) = algebraMap R B from RingHom.ext φ.commutes]
    exact Ideal.map_le_iff_le_comap.mp hq
  have hp' : m.map (algebraMap R A') ≤ maximalIdeal A' := by
    rw [IsScalarTower.algebraMap_eq R A A', ← Ideal.map_map, ←
      Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hp
  let d := relativeNodeLocalizedFibreHom (B := B) (L := B') m
  let b' := d.comp b
  have hd : d.toRingHom.FormallyEtale :=
    relativeNodeLocalizedFibreHom_formallyEtale (B := B) (L := B') m q.primeCompl
  let : Algebra N N' := b'.toRingHom.toAlgebra
  let : IsScalarTower K N N' := IsScalarTower.of_algebraMap_eq fun a => (b'.commutes a).symm
  let : FormallyEtale N N' := RingHom.formallyEtale_algebraMap.mp (hb.comp hd)
  let : FormallyEtale P A' := inferInstanceAs
    (FormallyEtale P (Localization p.primeCompl))
  have hw (i : Fin 2) : Ideal.Quotient.mk (m.map (algebraMap R B'))
      (φ' (algebraMap P A' (MvPolynomial.X i))) =
      algebraMap N N' (Ideal.Quotient.mk _ (MvPolynomial.X i)) := by
    change Ideal.Quotient.mk (m.map (algebraMap R B')) (t (algebraMap P A' (MvPolynomial.X i))) =
      d (b (Ideal.Quotient.mk _ (MvPolynomial.X i)))
    rw [← hCoord i, relativeNodeLocalizedFibreHom_mk, IsScalarTower.algebraMap_apply P A A']
    rw [show t (algebraMap A A' (algebraMap P A (MvPolynomial.X i))) =
      algebraMap B B' (φ (algebraMap P A (MvPolynomial.X i))) from
        Localization.localRingHom_to_map _ _ _ _ _]
  have hSub : p.primeCompl.map φ.toRingHom = q.primeCompl :=
    Submonoid.map_comap_eq_of_surjective surj q.primeCompl
  have hKer : RingHom.ker φ'.toRingHom =
      (RingHom.ker φ.toRingHom).map (algebraMap A A') :=
    IsLocalization.ker_map (S := A') B' φ.toRingHom hSub
  have hFG' : (RingHom.ker φ'.toRingHom).FG := hKer.symm ▸ hFG.map (algebraMap A A')
  obtain ⟨g, _, hg, hFibre⟩ :=
    relativeNodeLocalAmbientEquation_from_originalFibre_of_finiteKernel φ' hSurj hFG' m hp' hw
  let u := algebraMap P A (MvPolynomial.X 0)
  let v := algebraMap P A (MvPolynomial.X 1)
  have hEq₀ : (m.map (algebraMap R A)).map (algebraMap A A') = m.map (algebraMap R A') := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R A A']
  have hFibre₀ : g - algebraMap A A' (u * v) ∈ (m.map (algebraMap R A)).map (algebraMap A A') := by
    rw [hEq₀, map_mul, ← IsScalarTower.algebraMap_apply P A A', ←
      IsScalarTower.algebraMap_apply P A A']
    exact hFibre
  obtain ⟨e, he, G, hG, hGF⟩ := relativeNodeLiftedEquation_onPrincipalOpen
    (RingHom.ker φ.toRingHom) (m.map (algebraMap R A)) p
    hFG u v g (hKer.symm.trans hg) hFibre₀
  refine ⟨e, he, G, hG, ?_⟩
  rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq R A (Localization.Away e)] at hGF

set_option maxHeartbeats 500000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The same original diagram over a Noetherian base. -/
theorem relativeNodeAmbientImmersion_hasSplitFibreEquation
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsNoetherianRing A] [Module.Flat R B]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [FormallyEtale (MvPolynomial (Fin 2) R) A]
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (m : Ideal R) (q : Ideal B) [q.IsPrime] (hq : m.map (algebraMap R B) ≤ q) :
    let K := R ⧸ m
    let P := MvPolynomial (Fin 2) R
    let N := RelativeNodeBinaryFibreRing K
    let J := m.map (algebraMap R B)
    let p := q.comap φ.toRingHom
    ∀ (b : N →ₐ[K] (B ⧸ J)), b.toRingHom.FormallyEtale →
      (∀ i : Fin 2, Ideal.Quotient.mk J (φ (algebraMap P A (MvPolynomial.X i))) =
        b (Ideal.Quotient.mk _ (MvPolynomial.X i))) →
      ∃ d ∉ p, let T := Localization.Away d
        ∃ g : T, (RingHom.ker φ.toRingHom).map (algebraMap A T) = Ideal.span {g} ∧
          g - (algebraMap A T) (algebraMap P A (MvPolynomial.X 0) * algebraMap P A
            (MvPolynomial.X 1)) ∈
            m.map (algebraMap R T) :=
  relativeNodeAmbientImmersion_hasSplitFibreEquation_of_finiteKernel φ surj
    (IsNoetherian.noetherian _) m q hq

end WP.AlgebraicGeometry
