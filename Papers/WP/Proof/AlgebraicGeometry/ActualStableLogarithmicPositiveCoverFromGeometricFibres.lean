import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicPositiveCoverFlatDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePrimeFibreCechCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicPositiveCoverFromFibres
import Mathlib.FieldTheory.AlgebraicClosure

/-! The affine positive-cover criterion can use the geometric fibres
over the algebraic closures of the original residue fields. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev C := actualStableLogarithmicFiniteFrames F
private abbrev q := F.prestable.projection
private abbrev O (i : Fin (C F).size) := ((C F).opens i).val
private abbrev Z := Spec (CommRingCat.of R)
private abbrev k (z : Z (R := R)) := ↥((Z (R := R)).residueField z)
private abbrev fieldFamily (z : Z (R := R)) :=
  cartesianStableFamily F ((Z (R := R)).fromSpecResidueField z)
private abbrev closureMap (z : Z (R := R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (k z) (AlgebraicClosure (k z))))

/-- Covers of the genuine geometric stable logarithmic lines imply the
original positive cover once the finite positive Čech criterion holds. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_geometricFibreAffineCover
    (m : Z (R := R) → ℕ)
    (hFin : ∀ z d, m z ≤ d →
      actualRankOnePrimeLocalOrderedCech_positiveFinite (q F) (O F) (C F).frame (C F).covers z d)
    (hEx : ∀ z d, m z ≤ d → actualOrderedCechPositiveExact
      (actualRankOnePrimeResidueOrderedCech (q F) (O F) (C F).frame (C F).covers z d))
    (hGeo : ∀ z : Z (R := R), actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover
      (cartesianStableFamily (fieldFamily F z) (closureMap z))) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F := by
  apply actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_fibreAffinePositiveCover
    F m hFin hEx
  intro z
  exact actualStableLogarithmicFiniteFrameProj_inheritedAffinePositiveCover (K := k z) F
    ((Z (R := R)).fromSpecResidueField z)
    (actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_fieldExtension
      (R := k z) (K := AlgebraicClosure (k z)) (fieldFamily F z) (hGeo z))

/-- Both geometric fibre inputs, positive exactness and affine positive
covering, can be checked over the algebraic closure of each residue field. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_geometricFibreCech
    (m : Z (R := R) → ℕ)
    (hFin : ∀ z d, m z ≤ d →
      actualRankOnePrimeLocalOrderedCech_positiveFinite (q F) (O F) (C F).frame (C F).covers z d)
    (hEx : ∀ z d, m z ≤ d → actualOrderedCechPositiveExact
      (actualRankOnePrimeGeometricOrderedCech (q F) (O F) (C F).frame (C F).covers z d))
    (hGeo : ∀ z : Z (R := R), actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover
      (cartesianStableFamily (fieldFamily F z) (closureMap z))) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F := by
  let : IsProper (q F) := F.prestable.proper
  exact actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_geometricFibreAffineCover
    F m hFin (fun z d hm => actualRankOnePrimeResidueOrderedCech_positiveExact_of_algebraicClosure
      (q F) (O F) (C F).frame (C F).covers (fun i => ((C F).opens i).property) z d
      (hEx z d hm)) hGeo

private abbrev CechAtPrime (z : Z (R := R)) (d : ℕ) :=
  actualRankOnePrimeLocalOrderedCech (q F) (O F) (C F).frame (C F).covers z d

/-- Perfect models of the original local line-power complexes supply the
cohomological finiteness needed for the geometric fibre cover criterion. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_finiteProjectiveModels
    (m : Z (R := R) → ℕ)
    (hModel : ∀ z d, m z ≤ d →
      ∃ (P : CochainComplex (ModuleCat.{0} (Localization.AtPrime z.asIdeal)) ℤ)
        (b : ℕ) (model : P ⟶ (CechAtPrime F z d).extend ComplexShape.embeddingUpNat),
        QuasiIso model ∧ (∀ n : ℤ, (b : ℤ) ≤ n → Subsingleton (P.X n)) ∧
          (∀ n, Module.Finite (Localization.AtPrime z.asIdeal) (P.X n)) ∧
          (∀ n, Module.Projective (Localization.AtPrime z.asIdeal) (P.X n)))
    (hEx : ∀ z d, m z ≤ d → actualOrderedCechPositiveExact
      (actualRankOnePrimeGeometricOrderedCech (q F) (O F) (C F).frame (C F).covers z d))
    (hGeo : ∀ z : Z (R := R), actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover
      (cartesianStableFamily (fieldFamily F z) (closureMap z))) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F := by
  let : IsProper (q F) := F.prestable.proper
  let : Flat (q F) := F.prestable.flat
  have hAff (i : Fin (C F).size) : IsAffineOpen (O F i) := ((C F).opens i).property
  have hRes (z : Z (R := R)) (d : ℕ) (hm : m z ≤ d) :=
    actualRankOnePrimeResidueOrderedCech_positiveExact_of_algebraicClosure
      (q F) (O F) (C F).frame (C F).covers hAff z d (hEx z d hm)
  apply actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_geometricFibreAffineCover
    F m ?_ hRes hGeo
  intro z d hm
  obtain ⟨P, b, model, hq, hb, hf, hp⟩ := hModel z d hm
  let : QuasiIso model := hq
  exact actualRankOnePrimeLocalOrderedCech_positiveFinite_of_finiteProjectiveModel
    (q F) (O F) (C F).frame (C F).covers hAff z d model b hb hf hp (hRes z d hm)

end WP.AlgebraicGeometry.MarkedCurves
