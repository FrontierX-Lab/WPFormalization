import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicEtaleNodeComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicChartTraceTransition
import Mathlib.RingTheory.Flat.TorsionFree

/-! The original line differential in a monic projection chart has
the actual finite algebra trace as its fundamental class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {r : K[X]}

private abbrev A (r : K[X]) := Localization.Away r
private abbrev P (r : K[X]) := Polynomial (A r)
private abbrev B {r : K[X]} (p : P r) := AdjoinRoot p

variable (p : P r)

private instance monogenicTraceQuotientAlgebra : Algebra (P r) (B p) :=
  (AdjoinRoot.mk p).toAlgebra

private instance monogenicTraceQuotientTower : IsScalarTower K (P r) (B p) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Each ordered absolute coordinate of the original monic resolution
is its genuine differential in the original quotient algebra. -/
theorem actualMonogenicAbsoluteDifferentialProjection_basis (i : Fin 2) :
    actualMonogenicAbsoluteDifferentialProjection p (Pi.basisFun (B p) (Fin 2) i) =
      D K (B p) (AdjoinRoot.mk p (actualMonogenicAmbientCoordinateMap r (MvPolynomial.X i))) := by
  let F := (actualMonogenicAmbientCotangentBasis r).baseChange (B p)
  have h : F.equivFun.symm (Pi.basisFun (B p) (Fin 2) i) = F i := by
    apply F.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp only [Module.Basis.equivFun_apply, Module.Basis.repr_self, Pi.basisFun_apply]
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  change KaehlerDifferential.mapBaseChange K (P r) (B p)
    (F.equivFun.symm (Pi.basisFun (B p) (Fin 2) i)) = _
  rw [h, Module.Basis.baseChange_apply, actualMonogenicAmbientCotangentBasis_coordinate,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

variable (C : Type) [CommRing C] [Algebra K C] [Algebra (B p) C] [IsScalarTower K (B p) C]
  [Algebra.Etale (B p) C]

/-- After passage to a genuine étale refinement, the actual monic
coordinate basis vectors are still the differentials of the original functions. -/
theorem actualMonogenicEtaleDifferentialProjection_basis (i : Fin 2) :
    actualEtaleTwoGeneratorProjection C (actualMonogenicAbsoluteDifferentialProjection p)
      (Pi.basisFun C (Fin 2) i) =
      D K C (algebraMap (B p) C
        (AdjoinRoot.mk p (actualMonogenicAmbientCoordinateMap r (MvPolynomial.X i)))) := by
  let F := (Pi.basisFun (B p) (Fin 2)).baseChange C
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (B p) C
  have h : F.equivFun.symm (Pi.basisFun C (Fin 2) i) = F i := by
    apply F.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp only [Module.Basis.equivFun_apply, Module.Basis.repr_self, Pi.basisFun_apply]
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  change e (TensorProduct.AlgebraTensorModule.lTensor C C
    (actualMonogenicAbsoluteDifferentialProjection p)
    (F.equivFun.symm (Pi.basisFun C (Fin 2) i))) = _
  rw [h, Module.Basis.baseChange_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul,
    actualMonogenicAbsoluteDifferentialProjection_basis]
  apply e.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap _ _ _ _).symm

variable {p C} (hr : r ≠ 0) (hp : p.Monic)

set_option maxRecDepth 4000 in
omit [Algebra K C] [IsScalarTower K (B p) C] [Algebra.Etale (B p) C] in
private theorem actualMonogenicEtaleDualFrame_trace :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    actualMonogenicEtaleDualFrame hr hp C (algebraMap (B p) C (AdjoinRoot.mk p p.derivative)) =
      (1 : C) ⊗ₜ[B p] Algebra.trace (A r) (B p) := by
  let g := AdjoinRoot.mk p p.derivative
  let : IsDomain (A r) := IsLocalization.Away.isDomain _ hr
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let e : B p ≃ₐ[A r] B p := AlgEquiv.refl
  let F := actualMonogenicChartDualFrame hp e
  have hTrace : F g = Algebra.trace (A r) (B p) := by
    apply LinearMap.ext
    intro a
    rw [actualMonogenicChart_trace_eq_frame_derivative hp e]
    rw [show actualMonogenicChartDerivative e = g from AdjoinRoot.aeval_eq p.derivative]
    have hg : F g = g • F 1 := by rw [← F.map_smul, smul_eq_mul, mul_one]
    exact (congrFun (congrArg DFunLike.coe hg) a).trans
      (actualFiniteAlgebraDualModule_smul_apply g a (F 1))
  change (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl C C) F)
    ((TensorProduct.AlgebraTensorModule.rid (B p) C C).symm (algebraMap (B p) C g)) = _
  simp only [TensorProduct.AlgebraTensorModule.rid_symm_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← F.map_smul,
    smul_eq_mul, mul_one, hTrace]

set_option maxHeartbeats 840000 in
-- Compare the coefficient from the actual Kähler map with the polynomial trace expression.
/-- With the ordered wedge convention of the node adjunction, the
original line differential maps to the negative genuine trace on the
common étale chart. -/
theorem actualMonogenicEtaleFundamentalDifferential_lineTrace :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    actualMonogenicEtaleFundamentalDifferential hr hp C
      (D K C (algebraMap (B p) C (AdjoinRoot.of p (algebraMap K[X] (A r) Polynomial.X)))) =
      -((1 : C) ⊗ₜ[B p] Algebra.trace (A r) (B p)) := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  have hBasis := actualMonogenicEtaleDifferentialProjection_basis p C (1 : Fin 2)
  rw [actualMonogenicAmbientCoordinateMap_one, AdjoinRoot.mk_C] at hBasis
  rw [← hBasis, actualMonogenicEtaleFundamentalDifferential_wedge]
  have hWedge :
      rankTwoWedge (Pi.basisFun C (Fin 2) 1)
          (actualEtaleTwoGeneratorRelation C (actualMonogenicAbsoluteDifferentialRelation p)) =
        -(algebraMap (B p) C (AdjoinRoot.mk p p.derivative)) := by
    simp [rankTwoWedge, Pi.basisFun_apply, actualEtaleTwoGeneratorRelation,
      actualMonogenicAbsoluteDifferentialRelation_first]
  rw [hWedge, map_neg, actualMonogenicEtaleDualFrame_trace]

set_option maxRecDepth 2000 in
include hr hp in
omit [Algebra K C] [IsScalarTower K (B p) C] in
/-- Across the actual étale refinement, evaluation on the single genuine
trace determines every linear comparison from the monic finite-dual line
to a framed line. The regularity of the original monic derivative is
preserved by flatness. -/
theorem actualMonogenicEtaleDualFrame_trace_ext
    (hReg : IsRegular (AdjoinRoot.mk p p.derivative))
    {L : Type} [AddCommGroup L] [Module C L] (eL : C ≃ₗ[C] L) :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    ∀ f g : C ⊗[B p] Module.Dual (A r) (B p) →ₗ[C] L,
      f ((1 : C) ⊗ₜ[B p] Algebra.trace (A r) (B p)) =
        g ((1 : C) ⊗ₜ[B p] Algebra.trace (A r) (B p)) → f = g := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  intro f g he
  let φ := actualMonogenicEtaleDualFrame hr hp C
  let d := AdjoinRoot.mk p p.derivative
  have hd : IsSMulRegular C d := Module.Flat.isSMulRegular_of_isRegular hReg
  have hFrame (a : C) : φ a = a • φ 1 := by
    rw [← φ.map_smul, smul_eq_mul, mul_one]
  rw [← actualMonogenicEtaleDualFrame_trace (C := C) hr hp] at he
  change f (φ (algebraMap (B p) C d)) = g (φ (algebraMap (B p) C d)) at he
  rw [hFrame, map_smul, map_smul] at he
  have hOne : f (φ 1) = g (φ 1) := by
    apply eL.symm.injective
    apply hd
    simpa only [map_smul, Algebra.smul_def, Algebra.algebraMap_self_apply, smul_eq_mul]
      using congrArg eL.symm he
  apply LinearMap.ext
  intro v
  obtain ⟨a, rfl⟩ := φ.surjective v
  rw [hFrame, map_smul, map_smul, hOne]

end WP.AlgebraicGeometry
