import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeCechRelativeBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechInvariantCoverEquiv
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionFundamentalDescent

/-! Arbitrary relative base change of the actual node line, including its
fundamental coefficient on each original Kähler generator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TensorProduct KaehlerDifferential
open scoped AlgebraicGeometry

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R S A B C : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Algebra.Etale A B] [Module.FaithfullyFlat A B]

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

omit [Algebra.Etale A B] in
private theorem changedCoverFaithfullyFlat : Module.FaithfullyFlat SA SB :=
  Module.FaithfullyFlat.of_linearEquiv SA (SA ⊗[A] B)
    (affineRelativeCoverBaseChangeEquiv R S A B).symm.toLinearEquiv

local instance : Module.FaithfullyFlat SA SB := changedCoverFaithfullyFlat

private abbrev K {F G : Type} [CommRing F] [CommRing G] [Algebra F G] (u : (G ⊗[F] G)ˣ) :=
  LinearMap.ker (affineCechInvariantDifference u)

private abbrev U (c : ActualAffineRelativeNodeChartMaps R C B) :=
  actualEtaleNodeAdjunctionCechUnit (A := A) c

private abbrev U' (c : ActualAffineRelativeNodeChartMaps R C B) :=
  actualEtaleNodeAdjunctionCechUnit (A := SA) (c.baseChange S)

set_option maxHeartbeats 1200000 in
-- The comparison identifies the three literal submodules before applying descent.
/-- The original actual invariant module is preserved when both the
affine ground and its étale cover are changed along the relative base. -/
def actualEtaleNodeAdjunctionInvariant_relativeBaseChange
    (c : ActualAffineRelativeNodeChartMaps R C B) :
    SA ⊗[A] K (U (A := A) c) ≃ₗ[SA] K (U' (S := S) (A := A) c) := by
  let u := U (A := A) c
  let v := affineCechUnitBaseChange (T := SA) u
  let d := actualEtaleNodeAdjunctionCechUnit_diag (A := A) c
  let t := actualEtaleNodeAdjunctionCechUnit_cocycle (A := A) c
  let e := affineRelativeCoverBaseChangeEquiv R S A B
  let eK := affineCechInvariantKernel_coverEquiv e v
  have h := actualEtaleNodeAdjunctionCechUnit_relativeBaseChange (S := S) (A := A) c
  exact LinearEquiv.ofBijective (affineCechInvariantKernel_baseChangeMap u)
      (affineCechInvariantKernel_baseChangeMap_bijective u d t
        (affineCechUnitBaseChange_diagonal u d) (affineCechUnitBaseChange_cocycle u t)) ≪≫ₗ
    eK ≪≫ₗ LinearEquiv.ofEq _ _
      (congrArg (fun w : (SB ⊗[SA] SB)ˣ => LinearMap.ker (affineCechInvariantDifference w)) h)

/-- The changed invariant section has the literal pure tensor in the
actual changed cover, after identifying its two presentations. -/
theorem actualEtaleNodeAdjunctionInvariant_relativeBaseChange_tmul
    (c : ActualAffineRelativeNodeChartMaps R C B) (t : SA) (x : K (U (A := A) c)) :
    (actualEtaleNodeAdjunctionInvariant_relativeBaseChange c (t ⊗ₜ[A] x) : SB) =
      affineRelativeCoverBaseChangeEquiv R S A B (t ⊗ₜ[A] (x : B)) := rfl

omit [Module.FaithfullyFlat A B] in
private theorem invariant_D_readout (c : ActualAffineRelativeNodeChartMaps R C B) (a : A) :
    (actualEtaleNodeAdjunctionFundamental_invariant c (D R A a) : B) =
      actualAffineNodeDifferentialFrame c (D R B (algebraMap A B a)) := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
  change actualAffineNodeDifferentialFrame c (e ((1 : B) ⊗ₜ[A] D R A a)) = _
  congr 1
  apply e.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R A B a).symm

set_option maxHeartbeats 1200000 in
-- Both sides specialize the fundamental map in their original affine chart frames.
/-- The actual invariant comparison carries the fundamental differential
of each old coefficient to the fundamental differential after scalar change. -/
theorem actualEtaleNodeAdjunctionInvariant_relativeBaseChange_fundamental_D
    (c : ActualAffineRelativeNodeChartMaps R C B) (a : A) :
    actualEtaleNodeAdjunctionInvariant_relativeBaseChange
      c ((1 : SA) ⊗ₜ[A] actualEtaleNodeAdjunctionFundamental_invariant c (D R A a)) =
      actualEtaleNodeAdjunctionFundamental_invariant (c.baseChange S)
        (D S SA ((1 : S) ⊗ₜ[R] a)) := by
  apply Subtype.ext
  rw [actualEtaleNodeAdjunctionInvariant_relativeBaseChange_tmul, invariant_D_readout,
    invariant_D_readout]
  change affineRelativeCoverBaseChangeEquiv R S A B
      (((1 : S) ⊗ₜ[R] (1 : A)) ⊗ₜ[A]
        actualAffineNodeDifferentialFrame c (D R B (algebraMap A B a))) =
    actualAffineNodeDifferentialFrame (c.baseChange S)
      (D S SB (affineRelativeCoverBaseChangeMap R S A B ((1 : S) ⊗ₜ[R] a)))
  rw [affineRelativeCoverBaseChangeEquiv_tmul, affineRelativeCoverBaseChangeMap_tmul,
    map_one, one_mul]
  have h := actualAffineNodeDifferentialFrame_baseChange c S (D R B (algebraMap A B a))
  rw [KaehlerDifferential.map_D] at h
  exact h.symm

private abbrev line (c : ActualAffineRelativeNodeChartMaps R C B) :=
  recoveredAffineLineOfCechUnit (U (A := A) c) (actualEtaleNodeAdjunctionCechUnit_diag c)
    (actualEtaleNodeAdjunctionCechUnit_cocycle c)

private abbrev changedLine (c : ActualAffineRelativeNodeChartMaps R C B) :=
  recoveredAffineLineOfCechUnit (U' (A := A) (S := S) c)
    (actualEtaleNodeAdjunctionCechUnit_diag (c.baseChange S))
    (actualEtaleNodeAdjunctionCechUnit_cocycle (c.baseChange S))

/-- The actual recovered affine node line commutes with arbitrary relative base change. -/
def actualEtaleNodeAdjunctionCechLine_relativeBaseChange
    (c : ActualAffineRelativeNodeChartMaps R C B) : SA ⊗[A] line (A := A) c ≃ₗ[SA]
      changedLine (A := A) (S := S) c :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl SA SA)
      (recoveredAffineLineOfCechUnit_invariantKernel
        (U (A := A) c) (actualEtaleNodeAdjunctionCechUnit_diag c)
        (actualEtaleNodeAdjunctionCechUnit_cocycle c)) ≪≫ₗ
    actualEtaleNodeAdjunctionInvariant_relativeBaseChange c ≪≫ₗ
    (recoveredAffineLineOfCechUnit_invariantKernel
      (U' (A := A) (S := S) c) (actualEtaleNodeAdjunctionCechUnit_diag (c.baseChange S))
      (actualEtaleNodeAdjunctionCechUnit_cocycle (c.baseChange S))).symm

/-- Pullback of the genuine affine node line as an actual scheme module
is the genuine node line of the arbitrary changed relative affine chart. -/
def actualEtaleNodeAdjunctionCechSheaf_relativeBaseChange
    (c : ActualAffineRelativeNodeChartMaps R C B) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A SA)))).obj
      (actualEtaleNodeAdjunctionCechSheaf (A := A) c) ≅
        actualEtaleNodeAdjunctionCechSheaf (A := SA) (c.baseChange S) :=
  let a := CommRingCat.ofHom (algebraMap A SA)
  let e : (ModuleCat.extendScalars a.hom).obj (line (A := A) c) ≅
      changedLine (S := S) (A := A) c :=
    eqToIso (affineCoefficientExtension_obj (S := SA) (line (A := A) c)) ≪≫
      (actualEtaleNodeAdjunctionCechLine_relativeBaseChange c).toModuleIso
  (MarkedCurves.affineAssociatedModuleBaseChangeIso a).app (line (A := A) c) ≪≫
    (tilde.functor (CommRingCat.of SA)).mapIso e

end WP.AlgebraicGeometry.UniversalSmoothing
