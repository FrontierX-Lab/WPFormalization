import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleFactorNeighbourhood
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The original algebraic nodal chart of an actual smooth ambient equation in split quadratic form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra AlgebraicGeometry CategoryTheory KaehlerDifferential Module TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

private theorem etaleAmbientQuotient {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] (j : A →ₐ[R] T) (hj : j.toRingHom.Etale) (I : Ideal A) :
    (Ideal.quotientMapₐ (I.map j.toRingHom) j Ideal.le_comap_map).toRingHom.Etale := by
  let : Algebra A T := j.toRingHom.toAlgebra
  let : Algebra.Etale A T := hj
  change (algebraMap (A ⧸ I) (T ⧸ I.map (algebraMap A T))).Etale
  exact RingHom.etale_algebraMap.mpr (relativeNodeEtale_quotientMap I)

/-- A literal split quadratic ambient equation gives an actual original standard relative nodal diagram at the chosen point. -/
theorem relativeNodeOriginalEtaleFactorChart
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    (q : Ideal A) [q.IsPrime] (b : Basis (Fin 2) A Ω[A⁄R])
    (u v α β γ g : A) (h : R) (hu : u ∈ q) (hv : v ∈ q) (hα : α ∈ q) (hβ : β ∉ q) (hγ : γ ∈ q)
    (hBu : b 0 = KaehlerDifferential.D R A u) (hBv : b 1 = KaehlerDifferential.D R A v)
    (hg : g = α * u ^ 2 + β * u * v + γ * v ^ 2 - algebraMap R A h) (hgq : g ∈ q) :
    ∃ (Y : Scheme) (p : Y)
      (left : Y ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {g})))
      (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing R h))),
      Etale left ∧ Etale right ∧
      (left p).asIdeal.comap (Ideal.Quotient.mk (Ideal.span {g})) = q ∧
      left ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A ⧸ Ideal.span {g}))) =
        right ≫ relativeAffineNodeProjection h := by
  obtain ⟨E, _, _, j, p, coord, hj, hp, hEq, ⟨B⟩, hSpan⟩ :=
    relativeNodeEtaleFactor_hasCoordinates q b u v α β γ g h hu hv hα hβ hγ hBu hBv hg
  let : Algebra A E := j.toRingHom.toAlgebra
  let : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  let : Algebra.Etale A E := hj
  let : Algebra.Smooth R E := Algebra.Smooth.comp R A E
  let vE := fun i => KaehlerDifferential.D R E (coord i)
  obtain ⟨d, hd, basis, hBasis⟩ := relativeNodeBasis_away_of_spans_residue B vE p.asIdeal hSpan
  let T := Localization.Away d
  let : Algebra.Smooth R T := Algebra.Smooth.comp R E T
  let jT : A →ₐ[R] T := IsScalarTower.toAlgHom R A T
  let : Algebra.Etale E T := Algebra.Etale.of_isLocalizationAway d
  let : Algebra.Etale A T := Algebra.Etale.comp A E T
  let eDiff := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R E T
  let coordT := fun i => algebraMap E T (coord i)
  let basisT := basis.map eDiff
  have hCoords (i : Fin 2) : basisT i = KaehlerDifferential.D R T (coordT i) := by
    change eDiff (basis i) = _
    rw [hBasis]
    apply eDiff.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R E T (coord i)).symm
  have hEqT : jT g = coordT 0 * coordT 1 - algebraMap R T h := by
    change algebraMap E T (j g) = _
    rw [hEq, map_sub, map_mul, ← IsScalarTower.algebraMap_apply R E T]
  have hQ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap E T)) := by
    rw [PrimeSpectrum.localization_away_comap_range T d]
    exact hd
  obtain ⟨z, hz⟩ := hQ
  have hZ : z.asIdeal.comap jT.toRingHom = q := by
    change z.asIdeal.comap ((algebraMap E T).comp j.toRingHom) = q
    rw [← Ideal.comap_comap, show z.asIdeal.comap (algebraMap E T) = p.asIdeal from congrArg PrimeSpectrum.asIdeal hz, hp]
  let I : Ideal A := Ideal.span {g}
  let J : Ideal T := I.map jT.toRingHom
  let Q := T ⧸ J
  have hJ : J = Ideal.span {coordT 0 * coordT 1 - algebraMap R T h} := by
    change (Ideal.span ({g} : Set A)).map jT.toRingHom = _
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x : T => Ideal.span ({x} : Set T)) hEqT
  let leftRing : (A ⧸ I) →ₐ[R] Q := Ideal.quotientMapₐ J jT Ideal.le_comap_map
  let leftMap : Spec (CommRingCat.of Q) ⟶ Spec (CommRingCat.of (A ⧸ I)) :=
    Spec.map (CommRingCat.ofHom leftRing.toRingHom)
  have hLeft : Etale leftMap := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    exact etaleAmbientQuotient jT (RingHom.etale_algebraMap.mpr (Algebra.Etale.comp A E T)) I
  obtain ⟨rightMap, hRight, hRightGround⟩ :=
    relativeNodeHypersurface_hasOriginalEtaleChart coordT basisT hCoords h
  let e := Ideal.quotientEquivAlgOfEq R hJ
  let changeRight : Spec (CommRingCat.of Q) ⟶
      Spec (CommRingCat.of (T ⧸ Ideal.span {coordT 0 * coordT 1 - algebraMap R T h})) :=
    Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  let : Etale changeRight := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.Etale.of_bijective e.symm.bijective)
  let : Etale rightMap := hRight
  let right := changeRight ≫ rightMap
  have hJz : J ≤ z.asIdeal := by
    rw [Ideal.map_le_iff_le_comap, hZ]
    exact (Ideal.span_singleton_le_iff_mem q).mpr hgq
  let tz : Ideal Q := z.asIdeal.map (Ideal.Quotient.mk J)
  have htz : tz.IsPrime := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hJz)
  let pt : Spec (CommRingCat.of Q) := ⟨tz, htz⟩
  refine ⟨Spec (CommRingCat.of Q), pt, leftMap, right, hLeft, inferInstanceAs (Etale (changeRight ≫ rightMap)), ?_, ?_⟩
  · change (tz.comap leftRing.toRingHom).comap (Ideal.Quotient.mk I) = q
    rw [Ideal.comap_comap]
    have hfac : leftRing.toRingHom.comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp jT.toRingHom := rfl
    rw [hfac, ← Ideal.comap_comap]
    change ( (z.asIdeal.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J)).comap jT.toRingHom = q
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change (z.asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk J)).comap jT.toRingHom = q
    rw [Ideal.mk_ker, sup_eq_left.mpr hJz, hZ]
  · unfold right
    rw [Category.assoc, hRightGround]
    unfold leftMap changeRight
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact (leftRing.commutes r).trans (e.symm.commutes r).symm

end WP.AlgebraicGeometry
