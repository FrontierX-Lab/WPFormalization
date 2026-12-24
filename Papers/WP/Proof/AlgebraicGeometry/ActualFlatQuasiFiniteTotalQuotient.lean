import Papers.WP.Proof.Geometry.Node.NodeTotalQuotient
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Unramified.LocalStructure

/-! For an actual flat quasi-finite change of the split node, base
change of its genuine rational algebra is the new total quotient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open WP.Geometry.NodeAlgebra WP.Geometry.NodeNormalization
open scoped nonZeroDivisors TensorProduct WP.Geometry.NodeNormalization

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 2600000 in
-- Base change is a localization and regular elements of an Artinian ring are units.
/-- If the actual total quotient ring of the original base is Artinian,
it commutes with actual flat quasi-finite affine scalar change. -/
theorem actualFlatQuasiFinite_totalQuotient_isFractionRing
    (A T Q : Type) [CommRing A] [CommRing T] [CommRing Q]
    [Algebra A T] [Algebra A Q] [IsFractionRing A Q] [IsArtinianRing Q]
    [Module.Flat A T] [Algebra.QuasiFinite A T] :
    IsFractionRing T (T ⊗[A] Q) := by
  let S := Algebra.algebraMapSubmonoid T A⁰
  let _ : IsLocalization S (T ⊗[A] Q) := IsLocalization.tensor Q A⁰
  let _ : Module.Finite Q (Q ⊗[A] T) := Module.Finite.of_quasiFinite
  let _ : IsArtinianRing (Q ⊗[A] T) := IsArtinianRing.of_finite Q (Q ⊗[A] T)
  let _ : IsArtinianRing (T ⊗[A] Q) :=
    (Algebra.TensorProduct.comm A Q T).toRingEquiv.isArtinianRing
  have hIncl : S ≤ T⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_iff_left.mpr
    intro t ht
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T) ha
    simpa only [Algebra.smul_def, mul_zero] using ht
  apply IsLocalization.of_le (M := S) T⁰ hIncl
  intro t ht
  have hReg : algebraMap T (T ⊗[A] Q) t ∈ (T ⊗[A] Q)⁰ :=
    IsLocalization.nonZeroDivisors_le_comap S (T ⊗[A] Q) ht
  exact IsArtinianRing.isUnit_of_mem_nonZeroDivisors hReg

set_option maxHeartbeats 850000 in
-- Use the actual two fraction fields of the original branches.
/-- The total quotient ring on an actual affine étale chart of a split
node is precisely the scalar extension of the literal node fractions. -/
theorem actualEtaleSplitNode_totalQuotient_isFractionRing
    (K T : Type) [Field K] [CommRing T] [Algebra (CoordinateRing K) T]
    [Algebra.Etale (CoordinateRing K) T] :
    IsFractionRing T (T ⊗[CoordinateRing K] FractionRing (CoordinateRing K)) := by
  let A := CoordinateRing K
  let Q := FractionRing A
  let F := FractionRing (Polynomial K)
  let _ : Field F := inferInstanceAs (Field (FractionRing (Polynomial K)))
  let _ : Ring.KrullDimLE 0 F := by
    rw [Ring.krullDimLE_iff, ringKrullDim_eq_zero_of_field F]
    simp
  let _ : IsArtinianRing F :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  let _ : IsArtinianRing (BranchFractions K) := inferInstanceAs (IsArtinianRing (F × F))
  let _ : IsArtinianRing Q := (totalQuotientEquiv K).symm.toRingEquiv.isArtinianRing
  exact actualFlatQuasiFinite_totalQuotient_isFractionRing A T Q

end WP.AlgebraicGeometry.MarkedCurves
