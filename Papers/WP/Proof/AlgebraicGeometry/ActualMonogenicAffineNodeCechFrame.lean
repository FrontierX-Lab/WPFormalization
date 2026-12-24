import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicEtaleGroundAdjunctionComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicEtaleFundamentalBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeDifferentialFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionCechDescent
import Mathlib.RingTheory.Flat.TorsionFree

/-! The monic trace frame trivializes the original affine nodal
transition on the actual faithfully flat tensor-pair overlap. -/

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
private abbrev NC (R : Type) [CommRing R] (a : R) := NodeTensor.CoordinateRing R a
private abbrev xLine {r : K[X]} (p : P r) := AdjoinRoot.of p (algebraMap K[X] (A r) Polynomial.X)
private abbrev deriv {r : K[X]} (p : P r) := AdjoinRoot.mk p p.derivative

local instance actualMonogenicAffineNodeCechRing (R : Type) [CommRing R] (a : R) :
    CommRing (NC R a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing R a))

variable {p : P r} (hr : r ≠ 0) (hp : p.Monic)
  (C : Type) [CommRing C] [Algebra K C] [Algebra (B p) C] [IsScalarTower K (B p) C]
  [Algebra.Etale (B p) C]

/-- Read the monic fundamental differential in the actual finite-dual frame. -/
def actualMonogenicEtaleFundamentalCoefficient : Ω[C⁄K] →ₗ[C] C := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  exact (actualMonogenicEtaleDualFrame hr hp C).symm.toLinearMap.comp
    (actualMonogenicEtaleFundamentalDifferential hr hp C)

/-- The actual line coordinate differential has minus the monic
derivative as coefficient in the genuine source frame. -/
theorem actualMonogenicEtaleFundamentalCoefficient_line :
    actualMonogenicEtaleFundamentalCoefficient hr hp C
      (D K C (algebraMap (B p) C (xLine p))) = -(algebraMap (B p) C (deriv p)) := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  have hBasis := actualMonogenicEtaleDifferentialProjection_basis p C (1 : Fin 2)
  rw [actualMonogenicAmbientCoordinateMap_one, AdjoinRoot.mk_C] at hBasis
  rw [← hBasis, actualMonogenicEtaleFundamentalCoefficient, LinearMap.comp_apply,
    actualMonogenicEtaleFundamentalDifferential_wedge, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  simp [rankTwoWedge, Pi.basisFun_apply, actualEtaleTwoGeneratorRelation,
    actualMonogenicAbsoluteDifferentialRelation_first]

variable {R : Type} [CommRing R]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
-- Retain all the literal algebra maps encoded by the original affine node chart.
/-- The genuine monic and actual affine node coefficient maps differ
by multiplication by a unit on the same étale chart. -/
theorem exists_actualMonogenicEtaleAffineNodeCoefficientUnit
    (c : ActualAffineRelativeNodeChartMaps K R C) (hReg : IsRegular (deriv p)) :
    ∃ u : Cˣ, ∀ z, actualMonogenicEtaleFundamentalCoefficient hr hp C z =
      (u : C) * actualAffineNodeDifferentialFrame c z := by
  let : Algebra K R := c.coefficient.toAlgebra
  let : Algebra (NC R c.smoothing) C := c.coordinate.toAlgebra
  let : Algebra R C := (c.coordinate.comp (algebraMap R (NC R c.smoothing))).toAlgebra
  let : IsScalarTower K R C := IsScalarTower.of_algebraMap_eq' c.ground_eq.symm
  let : IsScalarTower R (NC R c.smoothing) C := IsScalarTower.of_algebraMap_eq' rfl
  let := c.coefficient_etale.toAlgebra
  let := c.coordinate_etale.toAlgebra
  let := actualUniversalNodeNativeAdjunctionModule R c.smoothing
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  obtain ⟨e, he⟩ := exists_actualMonogenicEtaleGroundNodeComparison hr hp C R c.smoothing hReg
  let nf := actualEtaleNodeAdjunctionFrame R c.smoothing C
  let mf := actualMonogenicEtaleDualFrame hr hp C
  let g := nf.trans (e.trans mf.symm)
  have h_g (x : C) : g x = x * g 1 := by
    rw [← smul_eq_mul, ← g.map_smul, smul_eq_mul, mul_one]
  let v : Cˣ :=
    ⟨g 1, g.symm 1, by rw [mul_comm, ← h_g, LinearEquiv.apply_symm_apply],
      by rw [← h_g, LinearEquiv.apply_symm_apply]⟩
  refine ⟨v, ?_⟩
  intro z
  let μ := actualEtaleNodeGroundFundamentalDifferential K R C c.smoothing
  have hs := DFunLike.congr_fun he z
  change e (μ z) = actualMonogenicEtaleFundamentalDifferential hr hp C z at hs
  change mf.symm (actualMonogenicEtaleFundamentalDifferential hr hp C z) =
    (v : C) * nf.symm (μ z)
  rw [← hs, ← mul_comm, ← h_g]
  change _ = mf.symm (e (nf (nf.symm _)))
  rw [LinearEquiv.apply_symm_apply]

private abbrev Pair (C : Type) {r : K[X]} (p : P r) [CommRing C] [Algebra (B p) C] :=
  C ⊗[B p] C

set_option maxRecDepth 4200 in
set_option maxHeartbeats 1600000 in
-- Read the original line coordinate through both genuine tensor projections.
/-- The actual nodal tensor-pair transition becomes trivial in the
monic finite-dual frame. The two comparison scalars are the original
restrictions of the same chart frame multiplier. -/
theorem exists_actualMonogenicAffineNodeCechFrame
    (c : ActualAffineRelativeNodeChartMaps K R C) (hReg : IsRegular (deriv p)) :
    ∃ v : Cˣ,
      (∀ z, actualMonogenicEtaleFundamentalCoefficient hr hp C z =
        (v : C) * actualAffineNodeDifferentialFrame c z) ∧
      (actualEtaleNodeAdjunctionCechUnit (A := B p) c : Pair C p) *
        Algebra.TensorProduct.includeRight (R := B p) (v : C) =
          Algebra.TensorProduct.includeLeft (R := B p) (S := B p) (v : C) := by
  let T := Pair C p
  let : Algebra.Etale (B p) T := actualEtaleAffineCechPair_etale (B p) C
  let l : C →ₐ[B p] T := Algebra.TensorProduct.includeLeft (R := B p) (S := B p)
  let s : C →ₐ[B p] T := Algebra.TensorProduct.includeRight (R := B p)
  let lK := l.restrictScalars K
  let sK := s.restrictScalars K
  let hl := actualEtaleAlgHom_of_etale l
  let hs := actualEtaleAlgHom_of_etale s
  let cL := c.refine lK hl
  let cR := c.refine sK hs
  let x := xLine p
  let d := deriv p
  let U := actualEtaleNodeAdjunctionCechUnit (A := B p) c
  obtain ⟨v, hv⟩ := exists_actualMonogenicEtaleAffineNodeCoefficientUnit hr hp C c hReg
  refine ⟨v, hv, ?_⟩
  let z := D K T (algebraMap (B p) T x)
  let bL := actualAffineNodeDifferentialFrame cL z
  let bR := actualAffineNodeDifferentialFrame cR z
  have hL : bL = l (actualAffineNodeDifferentialFrame c (D K C (algebraMap (B p) C x))) := by
    have hh := actualAffineNodeDifferentialFrame_refine_D c lK hl (algebraMap (B p) C x)
    change actualAffineNodeDifferentialFrame cL (D K T (l (algebraMap (B p) C x))) = _ at hh
    rw [l.commutes] at hh
    exact hh
  have hR : bR = s (actualAffineNodeDifferentialFrame c (D K C (algebraMap (B p) C x))) := by
    have hh := actualAffineNodeDifferentialFrame_refine_D c sK hs (algebraMap (B p) C x)
    change actualAffineNodeDifferentialFrame cR (D K T (s (algebraMap (B p) C x))) = _ at hh
    rw [s.commutes] at hh
    exact hh
  have hCoeff := hv (D K C (algebraMap (B p) C x))
  rw [actualMonogenicEtaleFundamentalCoefficient_line] at hCoeff
  have hVL : -(algebraMap (B p) T d) = l (v : C) * bL := by
    rw [hL, ← map_mul, ← hCoeff, map_neg, l.commutes]
  have hVR : -(algebraMap (B p) T d) = s (v : C) * bR := by
    rw [hR, ← map_mul, ← hCoeff, map_neg, s.commutes]
  have hChange : bR = (U : T) * bL :=
    actualAffineNodeDifferentialFrame_changeFrame cL cR z
  rw [hChange] at hVR
  change (U : T) * s (v : C) = l (v : C)
  have hd : IsSMulRegular T d := Module.Flat.isSMulRegular_of_isRegular hReg
  apply hd
  simp only [Algebra.smul_def]
  have hh : ((U : T) * s (v : C)) * bL = l (v : C) * bL := by
    calc
      _ = s (v : C) * ((U : T) * bL) := by ac_rfl
      _ = -(algebraMap (B p) T d) := hVR.symm
      _ = _ := hVL
  calc
    _ = -(l (v : C) * bL) * ((U : T) * s (v : C)) := by rw [← hVL, neg_neg]
    _ = -(l (v : C) * (((U : T) * s (v : C)) * bL)) := by ring
    _ = -(l (v : C) * (l (v : C) * bL)) := by rw [hh]
    _ = _ := by rw [← hVL]; ring

end WP.AlgebraicGeometry
