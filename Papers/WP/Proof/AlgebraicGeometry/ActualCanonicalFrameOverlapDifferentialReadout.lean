import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalTransitionReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleTransition

/-! A named actual affine overlap can recover its canonical frame
comparison from the coefficient of one true differential. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

variable {R : Type} [CommRing R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  {x y : X} (F : ActualRelativeCanonicalModuleFrame p x)
  (G : ActualRelativeCanonicalModuleFrame p y)
  {W : X.Opens} (hW : IsAffineOpen W) (i : W ≤ F.originalOpen) (j : W ≤ G.originalOpen)

/-- The genuine differential is read in the same affine extension of
the original canonical frame used by the transition. -/
def overlapDifferentialCoefficient (a : Γ(X, W)) : Γ(X, W) := by
  letI := F.ground
  letI := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  letI := actualAffineMapAlgebra (F.fromAffineOpen hW i)
  letI := F.overlapGroundTower hW i
  letI := F.overlapEtale hW i
  exact (extensionFrame (T := Γ(X, W)) F.frame).symm
    (F.line.extensionFundamental (T := Γ(X, W)) (D R Γ(X, W) a))

/-- The coefficient of the differential of an original affine coordinate
is the image of its actual coefficient before restriction. -/
theorem overlapDifferentialCoefficient_algebraMap (a : F.ring) :
    letI := F.ground
    letI := actualAffineMapAlgebra (F.fromAffineOpen hW i)
    F.overlapDifferentialCoefficient hW i (algebraMap F.ring Γ(X, W) a) =
      algebraMap F.ring Γ(X, W) (F.frame.symm (F.line.fundamental (D R F.ring a))) := by
  let := F.ground
  let := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let := actualAffineMapAlgebra (F.fromAffineOpen hW i)
  let := F.overlapGroundTower hW i
  let := F.overlapEtale hW i
  let T := Γ(X, W)
  let b := F.frame.symm (F.line.fundamental (D R F.ring a))
  change (extensionFrame (T := T) F.frame).symm
    (F.line.extensionFundamental (T := T) (D R T (algebraMap F.ring T a))) =
      algebraMap F.ring T b
  apply (extensionFrame (T := T) F.frame).injective
  rw [LinearEquiv.apply_symm_apply, extensionFrame_apply]
  change (AlgebraTensorModule.lTensor T T F.line.fundamental)
    ((tensorKaehlerEquivOfFormallyEtale R F.ring T).symm (D R T (algebraMap F.ring T a))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.lTensor_tmul]
  have hb : F.line.fundamental (D R F.ring a) = b • F.frame 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (F.frame.apply_symm_apply _).symm
  rw [hb, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

/-- The differential of the inverse of a genuine unit is read using
the same original frame and the actual affine ring multiplication. -/
theorem overlapDifferentialCoefficient_inv (u : Γ(X, W)ˣ) :
    F.overlapDifferentialCoefficient hW i (u⁻¹).val =
      -(u⁻¹).val ^ 2 * F.overlapDifferentialCoefficient hW i u.val := by
  let := F.ground
  let := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let := actualAffineMapAlgebra (F.fromAffineOpen hW i)
  let := F.overlapGroundTower hW i
  let := F.overlapEtale hW i
  have hD := (D R Γ(X, W)).leibniz_of_mul_eq_one u.inv_mul
  unfold overlapDifferentialCoefficient
  rw [hD, map_smul, map_smul, smul_eq_mul]

/-- The coefficient of an actual differential transforms by the same
unit as the actual canonical frame on this original affine overlap. -/
theorem overlapDifferentialCoefficient_change (a : Γ(X, W)) :
    G.overlapDifferentialCoefficient hW j a =
      (F.transition G hW i j).val * F.overlapDifferentialCoefficient hW i a := by
  let := F.ground
  let := G.ground
  let := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let := actualAffineMapAlgebra (F.fromAffineOpen hW i)
  let := actualAffineMapAlgebra (G.fromAffineOpen hW j)
  let := F.overlapGroundTower hW i
  let := G.overlapGroundTower hW j
  let := F.overlapEtale hW i
  let := G.overlapEtale hW j
  exact extensionTransition_mul_fundamentalCoefficient F.line G.line F.frame G.frame
    (D R Γ(X, W) a)

/-- One actual differential whose first coefficient is a unit
determines the whole canonical transition on this original overlap. -/
theorem transition_eq_of_overlapDifferentialCoefficient (a : Γ(X, W)) (u : Γ(X, W)ˣ)
    (ha : IsUnit (F.overlapDifferentialCoefficient hW i a))
    (h : G.overlapDifferentialCoefficient hW j a =
      u.val * F.overlapDifferentialCoefficient hW i a) :
    F.transition G hW i j = u := by
  let := F.ground
  let := G.ground
  let := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let := actualAffineMapAlgebra (F.fromAffineOpen hW i)
  let := actualAffineMapAlgebra (G.fromAffineOpen hW j)
  let := F.overlapGroundTower hW i
  let := G.overlapGroundTower hW j
  let := F.overlapEtale hW i
  let := G.overlapEtale hW j
  exact extensionTransition_eq_of_unitFundamentalCoefficient F.line G.line F.frame G.frame
    (D R Γ(X, W) a) u ha h

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame
