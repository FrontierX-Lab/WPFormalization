import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeRegularDifferentialDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

/-! The native affine canonical line of the original monic projection
is its finite dual on all genuine affine étale refinements. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {r : K[X]}

private abbrev A (r : K[X]) := Localization.Away r
private abbrev P (r : K[X]) := Polynomial (A r)
private abbrev B {r : K[X]} (p : P r) := AdjoinRoot p
private abbrev M {r : K[X]} (p : P r) := Module.Dual (A r) (B p)

variable {p : P r} (hr : r ≠ 0) (hp : p.Monic)
  (S T : Type) [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  [Algebra (B p) S] [Algebra (B p) T] [Algebra S T] [IsScalarTower (B p) S T]
  [IsScalarTower K (B p) S] [IsScalarTower K (B p) T] [IsScalarTower K S T]
  [Algebra.Etale (B p) S] [Algebra.Etale (B p) T] [Algebra.Etale S T]

set_option maxRecDepth 4200 in
/-- The genuine monic finite-dual coefficient of the original
differential commutes with a further actual étale refinement. -/
theorem actualMonogenicEtaleFundamentalCoefficient_baseChange_D (a : S) :
    algebraMap S T (actualMonogenicEtaleFundamentalCoefficient hr hp S (D K S a)) =
      actualMonogenicEtaleFundamentalCoefficient hr hp T (D K T (algebraMap S T a)) := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let f := actualMonogenicEtaleDualFrame hr hp S
  let g := actualMonogenicEtaleDualFrame hr hp T
  let x := actualMonogenicEtaleFundamentalCoefficient hr hp S (D K S a)
  let μ := actualMonogenicEtaleFundamentalDifferential hr hp S
  let ν := actualMonogenicEtaleFundamentalDifferential hr hp T
  have hBase := DFunLike.congr_fun
    (actualMonogenicEtaleFundamentalDifferential_baseChange hr hp S T)
    ((1 : T) ⊗ₜ[S] D K S a)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.lTensor_tmul,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D] at hBase
  have hCoef : f x = μ (D K S a) := f.apply_symm_apply _
  apply g.injective
  change g (algebraMap S T x) = g (g.symm (ν (D K T (algebraMap S T a))))
  rw [LinearEquiv.apply_symm_apply, ← hBase, ← hCoef,
    actualMonogenicEtaleDualFrame_baseChange, one_smul]

section Nodal

variable [Module.FaithfullyFlat S T] {R : Type} [CommRing R]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
-- The signed derivative remains regular in the genuine refined coefficient ring by flatness.
/-- On an actual affine étale refinement of the monic source, the
faithfully flat recovered node line is its literal pulled-back
finite dual, preserving the original fundamental differential. -/
theorem exists_actualMonogenicAffineCanonicalNodeComparison_etaleRefinement
    (c : ActualAffineRelativeNodeChartMaps K R T)
    (hReg : IsRegular (AdjoinRoot.mk p p.derivative)) :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    ∃ e : recoveredAffineLineOfCechUnit (actualEtaleNodeAdjunctionCechUnit (A := S) c)
        (actualEtaleNodeAdjunctionCechUnit_diag c) (actualEtaleNodeAdjunctionCechUnit_cocycle c)
          ≃ₗ[S] S ⊗[B p] M p,
      e.toLinearMap.comp (actualEtaleNodeAdjunctionFundamental_descended c) =
        actualMonogenicEtaleFundamentalDifferential hr hp S := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let x := algebraMap (B p) S (AdjoinRoot.of p (algebraMap K[X] (A r) Polynomial.X))
  let d := AdjoinRoot.mk p p.derivative
  let f := actualMonogenicEtaleFundamentalCoefficient hr hp S
  have hCoeff : f (D K S x) = -(algebraMap (B p) S d) :=
    actualMonogenicEtaleFundamentalCoefficient_line hr hp S
  have hnz : IsRegular (f (D K S x)) := by
    rw [hCoeff]
    have hd : IsSMulRegular S d := Module.Flat.isSMulRegular_of_isRegular hReg
    constructor
    · intro a b h
      apply hd
      simpa only [Algebra.smul_def, neg_mul, neg_inj] using h
    · intro a b h
      apply hd
      simpa only [Algebra.smul_def, mul_neg, neg_inj, mul_comm] using h
  obtain ⟨v, hv⟩ := exists_actualMonogenicEtaleAffineNodeCoefficientUnit hr hp T c hReg
  have hCompat (a : S) : algebraMap S T (f (D K S a)) =
      (v : T) * actualAffineNodeDifferentialFrame c (D K T (algebraMap S T a)) := by
    rw [actualMonogenicEtaleFundamentalCoefficient_baseChange_D hr hp S T]
    exact hv _
  obtain ⟨e, he⟩ :=
    exists_actualAffineCanonicalNodeComparison_of_regularDifferential c f x v hnz hCompat
  let m := actualMonogenicEtaleDualFrame hr hp S
  refine ⟨e.trans m, ?_⟩
  apply LinearMap.ext
  intro a
  have hh := DFunLike.congr_fun he a
  change e (actualEtaleNodeAdjunctionFundamental_descended c a) = f a at hh
  change m (e (actualEtaleNodeAdjunctionFundamental_descended c a)) =
    actualMonogenicEtaleFundamentalDifferential hr hp S a
  rw [hh]
  exact m.apply_symm_apply _

end Nodal

variable {S} in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 1600000 in
-- Use the smooth and nodal constructors of the actual, rather than an auxiliary, canonical line.
/-- A framed original relative affine canonical line on any actual
affine étale refinement of the monic source identifies with the
finite dual there and carries the original fundamental map. -/
theorem exists_actualMonogenicAffineCanonicalLineComparison
    (L : ActualRelativeAffineCanonicalLine K S) (F : S ≃ₗ[S] L.coefficientModule)
    (hReg : IsRegular (AdjoinRoot.mk p p.derivative)) :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    ∃ e : L.coefficientModule ≃ₗ[S] S ⊗[B p] M p,
      e.toLinearMap.comp L.fundamental = actualMonogenicEtaleFundamentalDifferential hr hp S := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  cases L with
  | smooth h =>
    obtain ⟨e, he⟩ := exists_actualMonogenicEtaleSmoothAdjunctionComparison hr hp S hReg F
    exact ⟨e, (LinearMap.comp_id _).trans he⟩
  | @nodal R T _ _ _ _ _ _ _ c =>
    let : Algebra (B p) T := ((algebraMap S T).comp (algebraMap (B p) S)).toAlgebra
    let : IsScalarTower (B p) S T := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower K (B p) T := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K T x = algebraMap S T (algebraMap (B p) S (algebraMap K (B p) x))
      rw [← IsScalarTower.algebraMap_apply K (B p) S, ← IsScalarTower.algebraMap_apply K S T]
    let : Algebra.Etale (B p) T := Algebra.Etale.comp (B p) S T
    exact exists_actualMonogenicAffineCanonicalNodeComparison_etaleRefinement hr hp S T c hReg

end WP.AlgebraicGeometry
