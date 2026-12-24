import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkLogarithmicChart
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCanonicalFrameNoPole
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericMapValuationLift
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleGluing

/-! The pullback of a genuine logarithmic generator through the lifted
generic map, measured in the Gauss derivation of the source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

variable {V : Type} [CommRing V] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection

/-- The exact affine frame used for the canonical module atlas on arbitrary bases. -/
def actualValuationCanonicalFrame (y : X F) : ActualRelativeCanonicalModuleFrame (p F) y := by
  let _ := F.prestable.proper
  let _ := F.prestable.flat
  let _ := F.prestable.lfp
  exact actualRelativeCanonicalModuleFrameChoice_arbitraryBase F.prestable.projection
    (fun K _ f => (F.prestable.geometricFibres K f).nodal) y

/-- The fundamental differential in the canonical frame on a smaller affine open. -/
def actualValuationFrameDerivative {y : X F} (U : (X F).affineOpens)
    (hu : U.val ≤ (actualValuationCanonicalFrame F y).originalOpen) :
    letI := actualAffineMapAlgebra (U.property.fromSpec ≫ p F)
    Derivation V Γ(X F,U.val) Γ(X F,U.val) :=
  letI := actualAffineMapAlgebra (U.property.fromSpec ≫ p F)
  let E := actualValuationCanonicalFrame F y
  actualCanonicalFrameDerivative (E.overlapCanonicalLine U.property hu)
    (E.overlapCanonicalFrame U.property hu)

variable [IsLocalRing V] {B : Type} [CommRing B] [IsDomain B] [ValuationRing B]
  [Algebra V B] [IsLocalHom (algebraMap V B)]
  (L : Type) [Field L] [Algebra B L] [IsFractionRing B L]
  (a : Spec (CommRingCat.of B) ⟶ X F) [Flat (Spec.algebraMap B L ≫ a)]
  [SurjectiveOnStalks (Spec.algebraMap B L ≫ a)]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2400000 in
-- Use the same image for the Cartier chart, the canonical generator and derivative detection.
/-- On a genuine target chart containing the centre, a differential comparison
against the actual marked generator is integral at the source valuation. -/
theorem actualTargetLogarithmicValuation (ha : a ≫ p F = Spec.algebraMap V B)
    {W : (X F).Opens} (hw : a (closedPoint B) ∈ W) :
    ∃ (U : (X F).affineOpens) (t : Γ(X F,U.val))
      (hu : U.val ≤ (actualValuationCanonicalFrame F (a (closedPoint B))).originalOpen)
      (hv : a ⁻¹ᵁ U.val = ⊤), U.val ≤ W ∧
      (actualStableMarkingDivisorIdeal F).ideal U = Ideal.span {t} ∧
      t ∈ nonZeroDivisorsRight Γ(X F,U.val) ∧
      let φ := (affineTargetSectionMap a hv).hom
      algebraMap B L (φ t) ≠ 0 ∧
      ∀ γ : Derivation V B B, (∀ b, b ∣ γ b) → (∃ b, γ b ≠ 0) →
        ∀ z : L, (∀ r, algebraMap B L (γ (φ r)) = z * algebraMap B L
          (φ (t * actualValuationFrameDerivative F U hu r))) →
          z ∈ Set.range (algebraMap B L) := by
  let y := a (closedPoint B)
  let E := actualValuationCanonicalFrame F y
  have hy : p F y = closedPoint V := by
    change (a ≫ p F) (closedPoint B) = _
    rw [ha]
    exact (isLocalHom_iff_comap_closedPoint _).mp inferInstance
  obtain ⟨U,t,hyU,hu,he,ht,hchart⟩ := actualStableClosedMark_logarithmicChart F y hy
    (show y ∈ E.originalOpen ⊓ W from ⟨E.originalOpen_mem,hw⟩)
  have hv : a ⁻¹ᵁ U.val = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem a hyU
  have hn := actualGenericMap_nonzeroCartierEquation (L := L) a U.property hv ht
  refine ⟨U,t,hu.trans inf_le_left,hv,hu.trans inf_le_right,he,ht,?_⟩
  intro φ
  refine ⟨hn,?_⟩
  intro γ hg hγ z hz
  let _ := actualAffineMapAlgebra (U.property.fromSpec ≫ p F)
  let _ : IsProper (p F) := F.prestable.proper
  have ho : Spec.algebraMap V Γ(X F,U.val) = U.property.fromSpec ≫ p F :=
    actualAffineMapAlgebra_SpecMap _
  have hft : LocallyOfFiniteType (Spec.algebraMap V Γ(X F,U.val)) := by
    rw [ho]
    infer_instance
  let _ : Algebra.FiniteType V Γ(X F,U.val) := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft)
  have hne := actualValuationLift_nonzeroDerivative (L := L) a U.property hv γ hγ
  refine actualValuedCanonicalFrame_logarithmic_integer
    (E.overlapCanonicalLine U.property (hu.trans inf_le_left))
    (E.overlapCanonicalFrame U.property (hu.trans inf_le_left)) φ γ hg hne t hn ?_ z hz
  rw [ho]
  exact hchart.imp (fun h => h.map φ) id

end WP.AlgebraicGeometry.MarkedCurves
