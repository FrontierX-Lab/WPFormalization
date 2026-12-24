import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicFractionDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAbsoluteDifferentialResolution
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAbsoluteAdjunctionDual
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleTwoGeneratorResolution
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionComparison

/-! On a common genuine étale refinement of a reduced monic
projection chart and a nodal chart, the absolute fundamental
differential identifies the finite dual and original native adjunction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {r : K[X]}

private abbrev A (r : K[X]) := Localization.Away r
private abbrev P (r : K[X]) := Polynomial (A r)
private abbrev B {r : K[X]} (p : P r) := AdjoinRoot p
private abbrev N (K : Type) [Field K] := NodeTensor.CoordinateRing K (0 : K)
private abbrev E (K : Type) [Field K] := actualUniversalNodeNativeAdjunction K (0 : K)
private abbrev V (C : Type) := Fin 2 → C

local instance monogenicNodeComparisonRing (K : Type) [Field K] : CommRing (N K) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing K (0 : K)))

variable {p : P r} (hr : r ≠ 0) (hp : p.Monic)
  (C : Type) [CommRing C] [Algebra K C] [Algebra (B p) C] [IsScalarTower K (B p) C]

/-- The finite-dual frame pulled back to the actual monic étale refinement. -/
def actualMonogenicEtaleDualFrame :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    C ≃ₗ[C] C ⊗[B p] Module.Dual (A r) (B p) := by
  let : IsDomain (A r) := IsLocalization.Away.isDomain _ hr
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  exact (TensorProduct.AlgebraTensorModule.rid (B p) C C).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl C C)
      (actualMonogenicChartDualFrame hp (AlgEquiv.refl : B p ≃ₐ[A r] B p))

variable [Algebra.Etale (B p) C]

private abbrev projection (p : P r) [Algebra (B p) C] [IsScalarTower K (B p) C]
    [Algebra.Etale (B p) C] :=
  actualEtaleTwoGeneratorProjection C (actualMonogenicAbsoluteDifferentialProjection p)

private abbrev relation (p : P r) [Algebra (B p) C] :=
  actualEtaleTwoGeneratorRelation C (actualMonogenicAbsoluteDifferentialRelation p)

private theorem projection_surjective : Function.Surjective (projection C p) :=
  actualEtaleTwoGeneratorProjection_surjective C _
    (actualMonogenicAbsoluteDifferentialProjection_surjective p)

private theorem projection_ker :
    (projection C p).ker = LinearMap.range (LinearMap.toSpanSingleton C (V C) (relation C p)) :=
  actualEtaleTwoGeneratorProjection_ker C _ _
    (actualMonogenicAbsoluteDifferentialProjection_ker p)

private def wedgeMap (w : V C) : V C →ₗ[C] C :=
  (LinearMap.proj (R := C) (φ := fun _ : Fin 2 => C) 0).smulRight (w 1) -
    (LinearMap.proj (R := C) (φ := fun _ : Fin 2 => C) 1).smulRight (w 0)

private theorem wedgeMap_apply (w a : V C) : wedgeMap C w a = rankTwoWedge a w := rfl

private theorem wedgeMap_kills_relation :
    (projection C p).ker ≤ (wedgeMap C (relation C p)).ker := by
  rw [projection_ker]
  rintro _ ⟨x, rfl⟩
  change wedgeMap C (relation C p) (x • relation C p) = 0
  rw [map_smul, wedgeMap_apply, show rankTwoWedge (relation C p) (relation C p) = 0 by
    simp only [rankTwoWedge, mul_comm ((relation C p) 1) ((relation C p) 0), sub_self], smul_zero]

/-- Wedge with the original monic relation gives the actual
fundamental differential in the pullback of the genuine finite dual. -/
def actualMonogenicEtaleFundamentalDifferential :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    Ω[C⁄K] →ₗ[C] C ⊗[B p] Module.Dual (A r) (B p) := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let wedge := (projection C p).ker.liftQ (wedgeMap C (relation C p))
    (wedgeMap_kills_relation (p := p) C)
  let coordinates := (projection C p).quotKerEquivOfSurjective
    (projection_surjective (p := p) C)
  exact (actualMonogenicEtaleDualFrame hr hp C).toLinearMap.comp
    (wedge.comp coordinates.symm.toLinearMap)

/-- The fundamental differential has the original normalized
wedge value on every pair of ambient coefficients. -/
theorem actualMonogenicEtaleFundamentalDifferential_wedge (x : V C) :
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    actualMonogenicEtaleFundamentalDifferential hr hp C
      (actualEtaleTwoGeneratorProjection C (actualMonogenicAbsoluteDifferentialProjection p) x) =
      actualMonogenicEtaleDualFrame hr hp C
        (rankTwoWedge x
          (actualEtaleTwoGeneratorRelation C
            (actualMonogenicAbsoluteDifferentialRelation p))) := by
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  change (actualMonogenicEtaleDualFrame hr hp C)
    (((projection C p).ker.liftQ (wedgeMap C (relation C p)) (wedgeMap_kills_relation (p := p) C))
      (((projection C p).quotKerEquivOfSurjective (projection_surjective (p := p) C)).symm
        (projection C p x))) = _
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

variable [CharZero K] [Algebra (N K) C] [IsScalarTower K (N K) C] [Algebra.Etale (N K) C]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
-- Use the two distinct quotient coefficient rings on the same actual étale overlap.
/-- The original étale nodal adjunction and the genuine projection
finite dual agree on the common chart, compatibly with their actual
fundamental differentials. -/
theorem exists_actualMonogenicEtaleNodeComparison [IsReduced (B p)] :
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B p)
    ∃ e : C ⊗[N K] E K ≃ₗ[C] C ⊗[B p] Module.Dual (A r) (B p),
      e.toLinearMap.comp (actualEtaleNodeFundamentalDifferential K (0 : K) C) =
        actualMonogenicEtaleFundamentalDifferential hr hp C := by
  let := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  let := actualFiniteAlgebraDualModule (R := A r) (B := B p)
  let : IsDomain (A r) := IsLocalization.Away.isDomain _ hr
  let : CharZero (A r) := charZero_of_injective_algebraMap (algebraMap K (A r)).injective
  let P := projection C p
  let w := relation C p
  let Q := actualEtaleNodeDifferentialProjection K (0 : K) C
  let v := actualEtaleNodeDifferentialRelation K (0 : K) C
  have hP := projection_surjective (p := p) C
  have hQ := actualEtaleNodeDifferentialProjection_surjective K (0 : K) C
  have hw := actualEtaleTwoGeneratorRelation_injective C
    (actualMonogenicAbsoluteDifferentialRelation p)
    (actualMonogenicAbsoluteDifferentialRelation_injective p
      (actualMonogenicDerivative_isRegular_of_reduced hp))
  obtain ⟨u, hu⟩ := exists_wedgeComparisonUnit_of_commonCokernel Q P hQ hP v w
    (actualEtaleNodeDifferentialRelation_injective K (0 : K) C) hw
    (actualEtaleNodeDifferentialProjection_ker K (0 : K) C) (projection_ker (p := p) C)
  let e := (actualEtaleNodeAdjunctionFrame K (0 : K) C).symm.trans
    ((LinearEquiv.smulOfUnit u).trans (actualMonogenicEtaleDualFrame hr hp C))
  refine ⟨e, ?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨a, rfl⟩ := hQ z
  obtain ⟨b, hb⟩ := hP (Q a)
  have hNode := actualEtaleNodeFundamentalDifferential_wedge (C := K) (B := C) (a := (0 : K)) a
  have hMonic := actualMonogenicEtaleFundamentalDifferential_wedge hr hp C b
  calc
    _ = e (actualEtaleNodeAdjunctionFrame K (0 : K) C (rankTwoWedge a v)) := congrArg e hNode
    _ = actualMonogenicEtaleDualFrame hr hp C (rankTwoWedge b w) := by
      rw [hu a b hb.symm]
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      rfl
    _ = actualMonogenicEtaleFundamentalDifferential hr hp C (P b) := hMonic.symm
    _ = _ := congrArg (actualMonogenicEtaleFundamentalDifferential hr hp C) hb

end WP.AlgebraicGeometry
