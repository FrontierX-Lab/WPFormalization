import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeLineBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

/-! The actual nodal affine presentation and its fundamental line after
arbitrary scalar extension of the original relative ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped AlgebraicGeometry
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R A C B : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
  [Algebra.Etale A B] [Module.FaithfullyFlat A B]
  (c : ActualAffineRelativeNodeChartMaps R C B) (S : Type) [CommRing S] [Algebra R S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra affineRelativeCoverBaseChangeAlgebra

local notation "SA" => S ⊗[R] A
local notation "SB" => S ⊗[R] B

local instance changedCoverGroundTower : IsScalarTower S SA SB :=
  IsScalarTower.of_algebraMap_eq fun s => by
    change s ⊗ₜ[R] (1 : B) = affineRelativeCoverBaseChangeMap R S A B (s ⊗ₜ[R] (1 : A))
    rw [affineRelativeCoverBaseChangeMap_tmul, map_one]

local instance : Algebra.Etale SA SB :=
  RingHom.etale_algebraMap.mp
    (affineRelativeCoverBaseChangeMap_etale R S A B (RingHom.etale_algebraMap.mpr inferInstance))

local instance : Module.FaithfullyFlat SA SB :=
  Module.FaithfullyFlat.of_linearEquiv SA (SA ⊗[A] B)
    (affineRelativeCoverBaseChangeEquiv R S A B).symm.toLinearEquiv

/-- The actual nodal canonical presentation on the changed affine chart. -/
def nodalBaseChange : ActualRelativeAffineCanonicalLine S SA :=
  .nodal _ SB (c.baseChange S)

/-- The comparison of original relative canonical coefficients on the
actual changed nodal affine chart. -/
def nodalBaseChangeCoefficient :
    SA ⊗[A] (ActualRelativeAffineCanonicalLine.nodal (R := R) (A := A) C B c).coefficientModule
      ≃ₗ[SA]
      (nodalBaseChange (A := A) c S).coefficientModule :=
  actualEtaleNodeAdjunctionCechLine_relativeBaseChange c

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1200000 in
-- Expose the same original fundamental section through both descent equivalences.
/-- The original normalized differential maps to the actual new
fundamental differential on each original affine generator. -/
theorem nodalBaseChangeCoefficient_fundamental (a : A) :
    nodalBaseChangeCoefficient (A := A) c S ((1 : SA) ⊗ₜ[A]
      (ActualRelativeAffineCanonicalLine.nodal (R := R) (A := A) C B c).fundamental (D R A a)) =
      (nodalBaseChange (A := A) c S).fundamental (D S SA (algebraMap A SA a)) := by
  let x := actualEtaleNodeAdjunctionFundamental_invariant c (D R A a)
  let y := actualEtaleNodeAdjunctionFundamental_invariant (c.baseChange S)
    (D S SA ((1 : S) ⊗ₜ[R] a))
  let e := recoveredAffineLineOfCechUnit_invariantKernel
    (actualEtaleNodeAdjunctionCechUnit (A := A) c)
    (actualEtaleNodeAdjunctionCechUnit_diag c) (actualEtaleNodeAdjunctionCechUnit_cocycle c)
  let e' := recoveredAffineLineOfCechUnit_invariantKernel
    (actualEtaleNodeAdjunctionCechUnit (A := SA) (c.baseChange S))
    (actualEtaleNodeAdjunctionCechUnit_diag (c.baseChange S))
    (actualEtaleNodeAdjunctionCechUnit_cocycle (c.baseChange S))
  change e'.symm (actualEtaleNodeAdjunctionInvariant_relativeBaseChange c
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl SA SA) e
      ((1 : SA) ⊗ₜ[A] e.symm x))) = e'.symm y
  rw [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.apply_symm_apply]
  exact congrArg e'.symm (actualEtaleNodeAdjunctionInvariant_relativeBaseChange_fundamental_D c a)

/-- The associated actual nodal line sheaf on the changed affine scheme
is the pullback of the original nodal line. -/
def nodalBaseChangeIso :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A SA)))).obj
      (ActualRelativeAffineCanonicalLine.nodal (R := R) (A := A) C B c).sheaf ≅
        (nodalBaseChange (A := A) c S).sheaf :=
  actualEtaleNodeAdjunctionCechSheaf_relativeBaseChange c

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
