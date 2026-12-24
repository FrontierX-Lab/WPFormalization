import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeOriginalImmersionChart
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAmbientFromOriginalAffineFibre

/-! A chart of the original split affine fibre extends to an actual étale relative node diagram. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

set_option maxHeartbeats 700000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The flat original affine curve has an exact relative standard node diagram at a split
node of its literal closed fibre. Both the source point and its original base are preserved. -/
theorem relativeNodeOriginalEtaleChart_of_affineFibre_arbitraryBase
    {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FinitePresentation R B] [Module.Flat R B]
    (m : Ideal R) (q : PrimeSpectrum B) (hq : m.map (algebraMap R B) ≤ q.asIdeal) :
    let K := R ⧸ m
    let N := RelativeNodeBinaryFibreRing K
    let J := m.map (algebraMap R B)
    ∀ (b : N →ₐ[K] (B ⧸ J)), b.toRingHom.FormallyEtale →
      (∀ i : Fin 2, b (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ q.asIdeal.map
        (Ideal.Quotient.mk J)) →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
        (left : Y ⟶ Spec (CommRingCat.of B))
        (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
        Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧ Etale left ∧ Etale right ∧
          left y = q ∧ left ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
            right ≫ relativeAffineNodeProjection h ≫
              Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
  intro K N J b hb hPoint
  let : Algebra N (B ⧸ J) := b.toRingHom.toAlgebra
  let : IsScalarTower R N (B ⧸ J) := IsScalarTower.of_algebraMap_eq
    (R := R) (S := N) (A := B ⧸ J) fun r => by
    change algebraMap R (B ⧸ J) r = b (algebraMap R N r)
    rw [IsScalarTower.algebraMap_apply R K (B ⧸ J), IsScalarTower.algebraMap_apply R K N,
      b.commutes]
  let : FormallyEtale N (B ⧸ J) := RingHom.formallyEtale_algebraMap.mp hb
  obtain ⟨w, hw, d, hd, E, φ, surj⟩ := relativeNodeAmbient_from_originalAffineFibre m q.asIdeal hq
  let P := MvPolynomial (Fin 2) R
  let T := Localization.Away d
  let a : P →ₐ[R] B := MvPolynomial.aeval w
  let aAlg := a.toRingHom.toAlgebra
  let : Algebra P B := aAlg
  let : SMul P B := aAlg.toSMul
  let : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  obtain ⟨z, hz⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap B T)) := by
    rw [PrimeSpectrum.localization_away_comap_range T d]
    exact hd
  have hzIdeal : z.asIdeal.comap (algebraMap B T) = q.asIdeal := congrArg PrimeSpectrum.asIdeal hz
  have hzBase : m.map (algebraMap R T) ≤ z.asIdeal := by
    rw [IsScalarTower.algebraMap_eq R B T, ← Ideal.map_map, Ideal.map_le_iff_le_comap]
    rwa [hzIdeal]
  let j := relativeNodeLocalizedFibreHom (B := B) (L := T) m
  let b' := j.comp b
  have hj : j.toRingHom.FormallyEtale :=
    relativeNodeLocalizedFibreHom_formallyEtale (B := B) (L := T) m (Submonoid.powers d)
  have hLift (i : Fin 2) : φ (algebraMap P E.Ring (MvPolynomial.X i)) = algebraMap B T (w i) := by
    rw [φ.commutes, IsScalarTower.algebraMap_apply P B T]
    exact congrArg (algebraMap B T) (MvPolynomial.aeval_X w i)
  have hw' (i : Fin 2) : Ideal.Quotient.mk J (w i) = b (Ideal.Quotient.mk _ (MvPolynomial.X i)) :=
    hw i
  have hCoord (i : Fin 2) : Ideal.Quotient.mk (m.map (algebraMap R T))
      (φ (algebraMap P E.Ring (MvPolynomial.X i))) =
      b' (Ideal.Quotient.mk _ (MvPolynomial.X i)) := by
    change Ideal.Quotient.mk (m.map (algebraMap R T)) _ = j (b (Ideal.Quotient.mk _ _))
    rw [hLift, ← hw' i, relativeNodeLocalizedFibreHom_mk]
  have hzCoords (i : Fin 2) : φ (algebraMap P E.Ring (MvPolynomial.X i)) ∈ z.asIdeal := by
    rw [hLift]
    change w i ∈ z.asIdeal.comap (algebraMap B T)
    rw [hzIdeal]
    have hu : w i ∈ (q.asIdeal.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) := by
      change Ideal.Quotient.mk J (w i) ∈ q.asIdeal.map (Ideal.Quotient.mk J)
      rw [hw' i]
      exact hPoint i
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ←
      RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr hq] at hu
    exact hu
  let : Algebra R E.Ring := ((algebraMap P E.Ring).comp (algebraMap R P)).toAlgebra
  let : IsScalarTower R P E.Ring := IsScalarTower.of_algebraMap_eq
    (R := R) (S := P) (A := E.Ring) fun _ => rfl
  let : Algebra.Smooth R E.Ring := relativeNodeSmoothAmbient_smooth R E.Ring
  let : Algebra.FinitePresentation B T :=
    IsLocalization.Away.finitePresentation d
  let : Algebra.FinitePresentation R T := Algebra.FinitePresentation.trans _ B _
  have hFG := Algebra.FinitePresentation.ker_fG_of_surjective (φ.restrictScalars R) surj
  obtain ⟨C, cRing, cAlg, h, Y, y, left₀, right, hc, hl, hr, hy, hGround⟩ :=
    relativeNodeOriginalEtaleChart_of_affineImmersion_of_finiteKernel (φ.restrictScalars R)
      surj hFG m z hzBase b' (hb.comp hj) hCoord hzCoords
  let inclusion : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B T))
  let : IsOpenImmersion inclusion := IsOpenImmersion.of_isLocalization d
  let : Etale left₀ := hl
  refine ⟨C, cRing, cAlg, h, Y, y, left₀ ≫ inclusion, right, hc,
    inferInstanceAs (Etale (left₀ ≫ inclusion)), hr, ?_, ?_⟩
  · change inclusion (left₀ y) = q
    rw [hy]
    exact hz
  · rw [Category.assoc]
    change left₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap B T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R B)) = _
    rw [← Spec.map_comp]
    change left₀ ≫ Spec.map (CommRingCat.ofHom ((algebraMap B T).comp (algebraMap R B))) = _
    rw [← IsScalarTower.algebraMap_eq R B T]
    exact hGround

set_option maxHeartbeats 700000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The same original diagram over a Noetherian base. -/
theorem relativeNodeOriginalEtaleChart_of_affineFibre
    {R B : Type} [CommRing R] [IsNoetherianRing R] [CommRing B] [Algebra R B]
    [Algebra.FiniteType R B] [Module.Flat R B]
    (m : Ideal R) (q : PrimeSpectrum B) (hq : m.map (algebraMap R B) ≤ q.asIdeal) :
    let K := R ⧸ m
    let N := RelativeNodeBinaryFibreRing K
    let J := m.map (algebraMap R B)
    ∀ (b : N →ₐ[K] (B ⧸ J)), b.toRingHom.FormallyEtale →
      (∀ i : Fin 2, b (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ q.asIdeal.map
        (Ideal.Quotient.mk J)) →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
        (left : Y ⟶ Spec (CommRingCat.of B))
        (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
        Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧ Etale left ∧ Etale right ∧
          left y = q ∧ left ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
            right ≫ relativeAffineNodeProjection h ≫ Spec.map (CommRingCat.ofHom (algebraMap R
              C)) :=
  let : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  relativeNodeOriginalEtaleChart_of_affineFibre_arbitraryBase m q hq

end WP.AlgebraicGeometry
