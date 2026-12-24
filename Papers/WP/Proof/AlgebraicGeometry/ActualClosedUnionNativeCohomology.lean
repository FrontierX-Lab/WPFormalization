import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionOrderedCechGenusH1
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeZero

/-! The native genus calculation for a genuine affine-intersection closed union. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
  (U : Fin m → X.Opens) (q : X ⟶ Spec (CommRingCat.of K)) (I J : X.IdealSheafData)

private abbrev S := actualClosedUnionOrderedCechShortComplex U q I J
private abbrev CI (L : X.IdealSheafData) :=
  actualFiniteOrderedCechComplex (actualClosedPartGroundStructureSheaf q L) U

private abbrev hF (n : ℕ) := HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) n

private def middleCohomologyIso (n : ℕ) :
    (S U q I J).X₂.homology n ≅ ModuleCat.of K ((CI U q I).homology n × (CI U q J).homology n) :=
  PreservesLimitPair.iso (hF (K := K) n) (CI U q I) (CI U q J) ≪≫
    IsLimit.conePointUniqueUpToIso (limit.isLimit _)
      (ModuleCat.binaryProductLimitCone ((CI U q I).homology n) ((CI U q J).homology n)).isLimit

/-- The two original closed parts in the closed-union short exact
sequence contribute the native first structure cohomology of each part. -/
def actualClosedUnion_middleHomologyOneEquiv
    (hCover : iSup U = ⊤) (hAffine : ∀ i, IsAffineOpen (U i)) :
    (S U q I J).X₂.homology 1 ≃ₗ[K]
      nativeStructureCohomology (I.subschemeι ≫ q) 1 ×
        nativeStructureCohomology (J.subschemeι ≫ q) 1 :=
  (middleCohomologyIso U q I J 1).toLinearEquiv ≪≫ₗ
    (actualFiniteOrderedCechPushforwardHomologyOneEquivNativeStructure I.subschemeι
      q U hCover hAffine).prodCongr
      (actualFiniteOrderedCechPushforwardHomologyOneEquivNativeStructure J.subschemeι
        q U hCover hAffine)

/-- Degree-one closed-union dimension formula with the original native
structure cohomology and the genuine degree-zero attaching map. -/
theorem actualClosedUnion_finrank_nativeH1 [X.IsSeparated]
    (hIJ : I ⊓ J = ⊥) (hCover : iSup U = ⊤) (hAffine : ∀ i, IsAffineOpen (U i))
    [IsAffine (I ⊔ J).subscheme]
    [FiniteDimensional K (nativeStructureCohomology q 1)]
    [FiniteDimensional K (nativeStructureCohomology (I.subschemeι ≫ q) 1)]
    [FiniteDimensional K (nativeStructureCohomology (J.subschemeι ≫ q) 1)]
    [FiniteDimensional K ((actualClosedPartGroundStructureSheaf q (I ⊔ J)).obj.obj (op ⊤))] :
    Module.finrank K (nativeStructureCohomology q 1) +
      Module.finrank K (LinearMap.range (HomologicalComplex.homologyMap (S U q I J).g 0).hom) =
    (Module.finrank K (nativeStructureCohomology (I.subschemeι ≫ q) 1) +
      Module.finrank K (nativeStructureCohomology (J.subschemeι ≫ q) 1)) +
      Module.finrank K ((actualClosedPartGroundStructureSheaf q (I ⊔ J)).obj.obj (op ⊤)) := by
  let a : (S U q I J).X₁.homology 1 ≃ₗ[K] nativeStructureCohomology q 1 :=
    actualFiniteOrderedCechHomologyOneEquivNativeStructure q U hCover hAffine
  let b := actualClosedUnion_middleHomologyOneEquiv U q I J hCover hAffine
  let c : (actualClosedPartGroundStructureSheaf q (I ⊔ J)).obj.obj (op ⊤) ≃ₗ[K]
      (S U q I J).X₃.homology 0 :=
    actualFiniteOrderedCechTopEquivHomologyZero
      (actualClosedPartGroundStructureSheaf q (I ⊔ J)) U hCover
  let : FiniteDimensional K ((S U q I J).X₁.homology 1) :=
    Module.Finite.of_surjective a.symm.toLinearMap a.symm.surjective
  let : FiniteDimensional K ((S U q I J).X₃.homology 0) :=
    Module.Finite.of_surjective c.toLinearMap c.surjective
  have h := actualClosedUnionOrderedCech_finrank_homology_one U q I J hIJ hAffine
    (actualClosedUnionOrderedCech_intersectionH1_zero U q I J hCover)
  change Module.finrank K ((S U q I J).X₁.homology 1) +
      Module.finrank K (LinearMap.range (HomologicalComplex.homologyMap (S U q I J).g 0).hom) =
    Module.finrank K ((S U q I J).X₂.homology 1) +
      Module.finrank K ((S U q I J).X₃.homology 0) at h
  rw [a.finrank_eq, b.finrank_eq, ← c.finrank_eq, Module.finrank_prod] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves
