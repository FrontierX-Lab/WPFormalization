import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicFundamentalLineTrace

/-! On a further genuine étale refinement, the scalar extension of
the original monic fundamental map is the actual refined map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {r : K[X]}

private abbrev A (r : K[X]) := Localization.Away r
private abbrev P (r : K[X]) := Polynomial (A r)
private abbrev B {r : K[X]} (p : P r) := AdjoinRoot p
private abbrev M {r : K[X]} (p : P r) := Module.Dual (A r) (B p)

variable {p : P r} (hr : r ≠ 0) (hp : p.Monic)
  (C T : Type) [CommRing C] [CommRing T]
  [Algebra (B p) C] [Algebra C T] [Algebra (B p) T] [IsScalarTower (B p) C T]

set_option maxRecDepth 3000 in
/-- The actual finite-dual frame commutes with cancellation of the
intermediate scalar tensor factor on the genuine refinement. -/
theorem actualMonogenicEtaleDualFrame_baseChange (t : T) (c : C) :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    TensorProduct.AlgebraTensorModule.cancelBaseChange (B p) C T T (M p)
      (t ⊗ₜ[C] actualMonogenicEtaleDualFrame hr hp C c) =
      t • actualMonogenicEtaleDualFrame hr hp T (algebraMap C T c) := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  simp only [actualMonogenicEtaleDualFrame, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.rid_symm_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    TensorProduct.smul_tmul', Algebra.smul_def, Algebra.algebraMap_self_apply, mul_comm]

variable [Algebra K C] [Algebra K T] [IsScalarTower K (B p) C] [IsScalarTower K (B p) T]
  [IsScalarTower K C T] [Algebra.Etale (B p) C] [Algebra.Etale (B p) T] [Algebra.Etale C T]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
-- Compute each original coordinate differential through the literal two tensor actions.
/-- The actual absolute monic fundamental differential commutes with
further genuine étale base change, including both coordinate generators. -/
theorem actualMonogenicEtaleFundamentalDifferential_baseChange :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (B p) C T T (M p)).toLinearMap.comp
      (TensorProduct.AlgebraTensorModule.lTensor T T
        (actualMonogenicEtaleFundamentalDifferential hr hp C)) =
    (actualMonogenicEtaleFundamentalDifferential hr hp T).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K C T).toLinearMap := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let L := (TensorProduct.AlgebraTensorModule.cancelBaseChange (B p) C T T (M p)).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor T T
      (actualMonogenicEtaleFundamentalDifferential hr hp C))
  let R := (actualMonogenicEtaleFundamentalDifferential hr hp T).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K C T).toLinearMap
  let Q := actualEtaleTwoGeneratorProjection C (actualMonogenicAbsoluteDifferentialProjection p)
  let Q' := actualEtaleTwoGeneratorProjection T (actualMonogenicAbsoluteDifferentialProjection p)
  change L = R
  have h (t : T) :
      (L.restrictScalars C).comp ((TensorProduct.mk C T Ω[C⁄K] t).comp Q) =
        (R.restrictScalars C).comp ((TensorProduct.mk C T Ω[C⁄K] t).comp Q) := by
    apply (Pi.basisFun C (Fin 2)).ext
    intro i
    let z := AdjoinRoot.mk p (actualMonogenicAmbientCoordinateMap r (MvPolynomial.X i))
    let x := Pi.basisFun C (Fin 2) i
    let x' := Pi.basisFun T (Fin 2) i
    let w := actualEtaleTwoGeneratorRelation C (actualMonogenicAbsoluteDifferentialRelation p)
    let w' := actualEtaleTwoGeneratorRelation T (actualMonogenicAbsoluteDifferentialRelation p)
    have hQ : Q x = D K C (algebraMap (B p) C z) :=
      actualMonogenicEtaleDifferentialProjection_basis p C i
    have hQ' : Q' x' = D K T (algebraMap (B p) T z) :=
      actualMonogenicEtaleDifferentialProjection_basis p T i
    have hCoef : algebraMap C T (rankTwoWedge x w) = rankTwoWedge x' w' := by
      fin_cases i <;>
        simp [x, x', w, w', rankTwoWedge, Pi.basisFun_apply, actualEtaleTwoGeneratorRelation,
          ← IsScalarTower.algebraMap_apply (B p) C T]
    change L (t ⊗ₜ[C] Q x) = R (t ⊗ₜ[C] Q x)
    calc
      _ = t • actualMonogenicEtaleDualFrame hr hp T (algebraMap C T (rankTwoWedge x w)) := by
        dsimp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [TensorProduct.AlgebraTensorModule.lTensor_tmul,
          actualMonogenicEtaleFundamentalDifferential_wedge,
          actualMonogenicEtaleDualFrame_baseChange]
      _ = t • actualMonogenicEtaleFundamentalDifferential hr hp T (Q' x') := by
        rw [hCoef, actualMonogenicEtaleFundamentalDifferential_wedge]
      _ = _ := by
        dsimp only [R, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [hQ, hQ', KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
          KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, map_smul,
          ← IsScalarTower.algebraMap_apply (B p) C T]
  apply LinearMap.restrictScalars_injective C
  apply TensorProduct.ext
  apply LinearMap.ext₂
  intro t z
  obtain ⟨x, rfl⟩ := actualEtaleTwoGeneratorProjection_surjective C _
    (actualMonogenicAbsoluteDifferentialProjection_surjective p) z
  exact DFunLike.congr_fun (h t) x

end WP.AlgebraicGeometry
