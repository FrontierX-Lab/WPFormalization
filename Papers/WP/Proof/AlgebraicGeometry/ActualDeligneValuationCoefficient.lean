import Papers.WP.Proof.AlgebraicGeometry.ActualStableValuationCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationLogarithmicTransition

/-! Gauss coefficients with independent source and target marking sets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]
    {g m n : ℕ} {F : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g m}
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)

private abbrev X := G.prestable.curve
private abbrev p := G.prestable.projection

variable {x : F.prestable.curve} (C : ActualStableGaussCentre K F x)
  (a : Spec (CommRingCat.of C.B) ⟶ X G)
  [hflat : Flat (Spec.algebraMap C.B C.L ≫ a)]
  [hsurj : SurjectiveOnStalks (Spec.algebraMap C.B C.L ≫ a)]

omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] in
private theorem flatOfMonoComp {S T U : Scheme.{0}} (i : S ⟶ T) (f : T ⟶ U)
    [Mono f] [Flat (i ≫ f)] : Flat i :=
  MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (g := f) (snd := i)
      (f := i ≫ f) ⟨Category.id_comp _⟩) inferInstance

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2100000 in
-- Obtain the scalar towers and both localization properties from the very same generic map.
omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] in
private theorem comparison (ha : a ≫ p G = Spec.algebraMap V C.B)
    (U : (X G).affineOpens)
    (hu : U.val ≤ (actualValuationCanonicalFrame G (a (closedPoint C.B))).originalOpen)
    (hv : a ⁻¹ᵁ U.val = ⊤) (t : Γ(X G,U.val))
    (ht : algebraMap C.B C.L (affineTargetSectionMap a hv t) ≠ 0) :
    let φ := (affineTargetSectionMap a hv).hom
    ∃! z : C.L, ∀ r, algebraMap C.B C.L (C.derivative (φ r)) = z * algebraMap C.B C.L
      (φ (t * actualValuationFrameDerivative G U hu r)) := by
  intro φ
  let A := Γ(X G,U.val)
  let _ := actualAffineMapAlgebra (U.property.fromSpec ≫ p G)
  let ρ := (algebraMap C.B C.L).comp φ
  let _ : Algebra A C.L := ρ.toAlgebra
  let _ : IsProper (p G) := G.prestable.proper
  have ho : Spec.algebraMap V A = U.property.fromSpec ≫ p G :=
    actualAffineMapAlgebra_SpecMap _
  have hft : LocallyOfFiniteType (Spec.algebraMap V A) := by rw [ho]; infer_instance
  let _ : Algebra.FiniteType V A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft)
  have hw : Spec.algebraMap A C.L ≫ U.property.fromSpec = Spec.algebraMap C.B C.L ≫ a := by
    change Spec.map (affineTargetSectionMap a hv ≫ CommRingCat.ofHom (algebraMap C.B C.L)) ≫ _ = _
    rw [Spec.map_comp,Category.assoc,specMap_affineTargetSectionMap]
  let _ : IsScalarTower V A C.L := by
    apply IsScalarTower.of_algebraMap_eq'
    have he : Spec.algebraMap A C.L ≫ Spec.algebraMap V A = Spec.algebraMap V C.L := by
      rw [ho,← Category.assoc,hw,Category.assoc,ha,actualSpecAlgebraMap_scalarTower]
    unfold Spec.algebraMap at he
    rw [← Spec.map_comp] at he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he.symm)
  let _ : Flat (Spec.algebraMap A C.L ≫ U.property.fromSpec) := hw.symm ▸ hflat
  let hfl : Flat (Spec.algebraMap A C.L) := flatOfMonoComp _ U.property.fromSpec
  let _ : Module.Flat A C.L := (RingHom.flat_algebraMap_iff (R := A) (S := C.L)).mp
    ((HasRingHomProperty.Spec_iff (P := @Flat)).mp hfl)
  let _ : SurjectiveOnStalks (Spec.algebraMap A C.L ≫ U.property.fromSpec) := hw.symm ▸ hsurj
  have hs : SurjectiveOnStalks (Spec.algebraMap A C.L) :=
    SurjectiveOnStalks.of_comp _ U.property.fromSpec
  let _ := actualFlatGenericField_localization (A := A) (L := C.L)
    (SurjectiveOnStalks.Spec_iff.mp hs)
  let E := actualValuationCanonicalFrame G (a (closedPoint C.B))
  exact actualGenericLogarithmicCoefficient_exists
    (Ideal.comap (algebraMap A C.L) ⊥).primeCompl
    (E.overlapCanonicalLine U.property hu) (E.overlapCanonicalFrame U.property hu)
    C.frame φ (fun _ => rfl) t ht

set_option maxRecDepth 3600 in
-- Integrality holds in the prescribed frame, with its original normalization.
/-- The actual target logarithmic generator has a unique coefficient in the
generic field and that coefficient belongs to the Gauss valuation ring. -/
theorem coefficient (ha : a ≫ p G = Spec.algebraMap V C.B)
    {W : (X G).Opens} (hw : a (closedPoint C.B) ∈ W) :
    ∃ (U : (X G).affineOpens) (t : Γ(X G,U.val))
      (hu : U.val ≤ (actualValuationCanonicalFrame G (a (closedPoint C.B))).originalOpen)
      (hv : a ⁻¹ᵁ U.val = ⊤), U.val ≤ W ∧
      (actualStableMarkingDivisorIdeal G).ideal U = Ideal.span {t} ∧
      t ∈ nonZeroDivisorsRight Γ(X G,U.val) ∧
      let φ := (affineTargetSectionMap a hv).hom
      algebraMap C.B C.L (φ t) ≠ 0 ∧
      ∃ z : C.B, z ≠ 0 ∧ (∀ r, C.derivative (φ r) =
        z * φ (t * actualValuationFrameDerivative G U hu r)) ∧
      ∀ w : C.L, (∀ r, algebraMap C.B C.L (C.derivative (φ r)) =
        w * algebraMap C.B C.L (φ (t * actualValuationFrameDerivative G U hu r))) →
          w = algebraMap C.B C.L z := by
  obtain ⟨U,t,hu,hv,hle,he,ht,hn,H⟩ := actualTargetLogarithmicValuation G C.L a ha hw
  obtain ⟨w,hw',uniq⟩ := comparison G C a ha U hu hv t hn
  obtain ⟨z,rfl⟩ := H C.derivative C.dvd_derivative C.derivative_nonzero w hw'
  refine ⟨U,t,hu,hv,hle,he,ht,hn,z,?_,?_,uniq⟩
  · obtain ⟨r,hr⟩ := actualValuationLift_nonzeroDerivative (L := C.L) a U.property hv
      C.derivative C.derivative_nonzero
    intro h
    apply hr
    apply IsFractionRing.injective C.B C.L
    exact (hw' r).trans (by rw [h,map_zero,zero_mul])
  · intro r
    apply IsFractionRing.injective C.B C.L
    rw [map_mul]
    exact hw' r

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
