import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicGeometricFibreNativeH1Finite
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeZero

/-! Native degree-zero cohomology of the original logarithmic line powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.AffineH1

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev S := (forgetCoefficients (J := Opens.grothendieckTopology X)).obj (F q M)

/-- Native degree zero identifies with the true global sections over the
original affine ground, with their original scalar action. -/
def actualNativeAffineModuleCohomologyZeroEquiv :
    actualNativeAffineModuleCohomology q M 0 ≃ₗ[R] (F q M).obj.obj (op ⊤) := by
  let := structureHasExt X
  refine { __ := Sheaf.H.equiv₀ (S q M) isTerminalTop, map_smul' := ?_ }
  intro a x
  refine (Sheaf.H.equiv₀_naturality isTerminalTop (coefficientAction (F q M) a) x).symm.trans ?_
  rfl

end WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.AlgebraicGeometry.AffineH1

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev q := F.prestable.projection
private abbrev p := pullback.snd (q F) y
private abbrev L := actualStableLogarithmicGeometricFibrePower F y
private abbrev C := actualStableLogarithmicFiniteFrames F
private abbrev V (i : Fin (C F).size) := pullback.fst (q F) y ⁻¹ᵁ ((C F).opens i).val
private abbrev G (d : ℕ) := (affineGroundModuleSheafFunctor (p F y)).obj (L F y d)

/-- Ordered degree-zero Čech cohomology of the literal inherited logarithmic
line equals native degree-zero cohomology on the same original fibre. -/
def actualStableLogarithmicGeometricFibrePower_orderedCechH0EquivNative (d : ℕ) :
    (actualFiniteOrderedCechComplex (G F y d) (V F y)).homology 0 ≃ₗ[K]
      actualNativeAffineModuleCohomology (p F y) (L F y d) 0 := by
  have hV : iSup (V F y) = ⊤ :=
    (pullback.fst (q F) y).iSup_preimage_eq_top (C F).covers
  exact (actualFiniteOrderedCechTopEquivHomologyZero (G F y d) (V F y) hV).symm ≪≫ₗ
    (actualNativeAffineModuleCohomologyZeroEquiv (p F y) (L F y d)).symm

/-- All nonnegative powers of the original stable logarithmic line have
finite native degree-zero cohomology on each original geometric field fibre. -/
theorem actualStableLogarithmicGeometricFibrePower_nativeH0_finite
    [IsAlgClosed K] (d : ℕ) :
    Module.Finite K (actualNativeAffineModuleCohomology (p F y) (L F y d) 0) := by
  let : Module.Finite K ((G F y d).obj.obj (op ⊤)) :=
    actualStableLogarithmicGeometricFibrePower_globalSections_finite F y d
  let e := actualNativeAffineModuleCohomologyZeroEquiv (p F y) (L F y d)
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

/-- Degree-zero homology of the original finite logarithmic frame Čech
complex is finite over the actual geometric fibre field. -/
theorem actualStableLogarithmicGeometricFibrePower_orderedCechH0_finite
    [IsAlgClosed K] (d : ℕ) :
    Module.Finite K ((actualFiniteOrderedCechComplex (G F y d) (V F y)).homology 0) := by
  let : Module.Finite K (actualNativeAffineModuleCohomology (p F y) (L F y d) 0) :=
    actualStableLogarithmicGeometricFibrePower_nativeH0_finite F y d
  let e := actualStableLogarithmicGeometricFibrePower_orderedCechH0EquivNative F y d
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

end WP.AlgebraicGeometry.MarkedCurves
