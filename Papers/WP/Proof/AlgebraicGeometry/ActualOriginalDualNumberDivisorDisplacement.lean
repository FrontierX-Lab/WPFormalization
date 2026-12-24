import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalAffineDualNumberAutomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDivisorTangentRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualDualNumberAffineDerivation
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierCutCycleCover

/-! A dual-number automorphism fixing the actual points of an original
reduced divisor has displacement in its defining ideal on every affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K))

private abbrev d := Spec.algebraMap K K[ε]
private abbrev B := pullback q (d (K := K))
private abbrev A (U : X.affineOpens) := Γ(X, U.val)
private abbrev chart (U : X.affineOpens) := U.property.fromSpec

variable (a : B q ≅ B q)
  (ha : actualDualNumberClosedFibre q ≫ a.hom = actualDualNumberClosedFibre q)
  (hGround : a.hom ≫ pullback.snd q (d (K := K)) = pullback.snd q (d (K := K)))

omit [IsAlgClosed K] in
private theorem affineChart_finiteType [LocallyOfFiniteType q] (U : X.affineOpens) :
    let : Algebra K (A U) := actualAffineMapAlgebra (chart U ≫ q)
    Algebra.FiniteType K (A U) := by
  let : Algebra K (A U) := actualAffineMapAlgebra (chart U ≫ q)
  have hg : Spec.algebraMap K (A U) = chart U ≫ q := Spec.map_preimage _
  have h₀ : LocallyOfFiniteType (chart U ≫ q) := inferInstance
  have hL : LocallyOfFiniteType (Spec.algebraMap K (A U)) := hg.symm ▸ h₀
  exact RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hL)

omit [IsAlgClosed K] in
private theorem affinePoint_over (U : X.affineOpens) :
    let : Algebra K (A U) := actualAffineMapAlgebra (chart U ≫ q)
    ∀ p : A U →ₐ[K] K,
      (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ chart U) ≫ q = 𝟙 _ := by
  let : Algebra K (A U) := actualAffineMapAlgebra (chart U ≫ q)
  change ∀ p : A U →ₐ[K] K,
    (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ chart U) ≫ q = 𝟙 _
  intro p
  have hg : Spec.algebraMap K (A U) = chart U ≫ q := Spec.map_preimage _
  rw [Category.assoc, ← hg, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext p.commutes

variable (I : X.IdealSheafData) [IsReduced I.subscheme]

set_option maxHeartbeats 1200000 in
-- Keep the literal quotient chart and the original marked projection throughout.
/-- If the original dual-number automorphism fixes every extended rational
section through the actual reduced divisor, then each affine displacement
lies in that divisor's actual ideal on the original curve. -/
theorem actualOriginalAffineDualNumber_displacement_mem_ideal [LocallyOfFiniteType q]
    (hFix : ∀ (σ : Spec (CommRingCat.of K) ⟶ I.subscheme)
      (hs : (σ ≫ I.subschemeι) ≫ q = 𝟙 _),
      actualDualNumberMarkedSection q (σ ≫ I.subschemeι) hs ≫ a.hom =
        actualDualNumberMarkedSection q (σ ≫ I.subschemeι) hs)
    (U : X.affineOpens) (x : A U) :
    (actualOriginalAffineDualNumberCoordinateMap q U a ha hGround (inl x)).snd ∈ I.ideal U := by
  let : Algebra K (A U) := actualAffineMapAlgebra (chart U ≫ q)
  let : Algebra.FiniteType K (A U) := affineChart_finiteType q U
  let J := I.ideal U
  let Q := A U ⧸ J
  let j := actualIdealSheafChartMap I U J rfl
  let : IsReduced (Spec (CommRingCat.of Q)) := isReduced_of_isOpenImmersion j
  let : _root_.IsReduced Q := (affine_isReduced_iff (CommRingCat.of Q)).mp inferInstance
  let : Algebra.FiniteType K Q := inferInstance
  let π : A U →ₐ[K] Q := Ideal.Quotient.mkₐ K J
  let f := actualOriginalAffineDualNumberCoordinateMap q U a ha hGround
  have hReduction (y : A U) : (f (inl y)).fst = y :=
    actualOriginalAffineDualNumberCoordinateMap_reduction q U a ha hGround (inl y)
  let e := actualDualNumberAffineDerivation f hReduction
  have hEval (p : Q →ₐ[K] K) (y : A U) : p (π (e y)) = 0 := by
    let σ := Spec.map (CommRingCat.ofHom p.toRingHom) ≫ j
    have hσ : Spec.map (CommRingCat.ofHom (p.comp π).toRingHom) ≫ chart U =
        σ ≫ I.subschemeι := by
      change Spec.map (CommRingCat.ofHom (p.comp π).toRingHom) ≫ chart U =
        (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ j) ≫ I.subschemeι
      rw [Category.assoc, actualIdealSheafChartMap_toAmbient, ← Spec.map_comp_assoc]
      rfl
    have hs : (σ ≫ I.subschemeι) ≫ q = 𝟙 _ := by
      rw [← hσ]
      exact affinePoint_over q U (p.comp π)
    exact actualOriginalAffineDualNumber_displacement_at_mark q U a ha hGround
      (σ ≫ I.subschemeι) hs (hFix σ hs) (p.comp π) hσ y
  let z := actualAffineDivisorDerivation π e hEval x
  have hz : (z : A U) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp z.property
  exact hz

end WP.AlgebraicGeometry.MarkedCurves
