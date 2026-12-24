import Papers.WP.Proof.AlgebraicGeometry.FlatIdealAndDualBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian

/-! The actual dual of an ideal sheaf on an affine open of a locally Noetherian scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

universe u
variable {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData) {U V : X.affineOpens} [hVU : Fact (V ≤ U)]

private abbrev A (U : X.affineOpens) := Γ(X, U)
private abbrev h : V ≤ U := hVU.out
private abbrev f : A U →+* A V := openCoefficientRestriction (h (U := U) (V := V))
local instance affineIdealRestrictionAlgebra : Algebra (A U) (A V) := (f (U := U) (V := V)).toAlgebra

private abbrev φ : A U ⟶ A V :=
  X.presheaf.map (homOfLE (show V.val ≤ U.val from h (U := U) (V := V))).op

local instance affineIdealRestrictionFlat : Module.Flat (A U) (A V) := by
  let g := φ (U := U) (V := V)
  have : IsOpenImmersion (Spec.map g) :=
    affineOpenCoefficientRestriction_isOpenImmersion (U := U.val) (V := V.val)
      U.property V.property (show V.val ≤ U.val from h (U := U) (V := V))
  have hg : Flat (Spec.map g) := inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @Flat) (φ := g)).mp hg

local instance affineIdealFinitePresentation (U : X.affineOpens) : Module.FinitePresentation (A U) (I.ideal U) := by
  have : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  exact Module.finitePresentation_of_finite _ _

/-- The actual ideal restriction is the ring restriction on original ideal elements. -/
def affineIdealSheafRestriction : I.ideal U →ₛₗ[f (U := U) (V := V)] I.ideal V where
  toFun z := ⟨f (U := U) (V := V) z.val, I.ideal_le_comap_ideal (h (U := U) (V := V)) z.property⟩
  map_add' x y := Subtype.ext ((f (U := U) (V := V)).map_add x.val y.val)
  map_smul' r z := Subtype.ext ((f (U := U) (V := V)).map_mul r z.val)

private def idealRestrictionEquiv : A V ⊗[A U] I.ideal U ≃ₗ[A V] I.ideal V :=
  (flatIdealBaseChange (S := A V) (I.ideal U)).trans (LinearEquiv.ofEq _ _ (I.map_ideal (h (U := U) (V := V))))

omit [IsLocallyNoetherian X] in
private theorem idealRestrictionEquiv_one_tmul (z : I.ideal U) :
    idealRestrictionEquiv (U := U) (V := V) I ((1 : A V) ⊗ₜ[A U] z) = affineIdealSheafRestriction (U := U) (V := V) I z := by
  apply Subtype.ext
  change (flatIdealBaseChange (S := A V) (I.ideal U) ((1 : A V) ⊗ₜ[A U] z)).val = f (U := U) (V := V) z.val
  rw [flatIdealBaseChange_tmul, mul_one]
  rfl

/-- The actual finite-presentation duals of the defining ideals form the
canonical affine scalar extensions of each other. -/
def affineIdealSheafDualScalarChange :
    A V ⊗[A U] Module.Dual (A U) (I.ideal U) ≃ₗ[A V] Module.Dual (A V) (I.ideal V) :=
  (flatIdealDualBaseChange (S := A V) (I.ideal U)).trans
    (LinearEquiv.congrLeft (A V) (A V) (LinearEquiv.ofEq _ _ (I.map_ideal (h (U := U) (V := V)))))

/-- The actual functional on the smaller affine open is determined by base
change of the original functional on all original ideal sections. -/
def affineIdealSheafDualRestriction :
    Module.Dual (A U) (I.ideal U) →ₛₗ[f (U := U) (V := V)] Module.Dual (A V) (I.ideal V) where
  toFun F := affineIdealSheafDualScalarChange (U := U) (V := V) I ((1 : A V) ⊗ₜ[A U] F)
  map_add' F G := by rw [tmul_add, map_add]
  map_smul' r F := by
    rw [← TensorProduct.smul_tmul r (1 : A V) F, Algebra.smul_def, mul_one]
    change affineIdealSheafDualScalarChange (U := U) (V := V) I ((f (U := U) (V := V) r) ⊗ₜ[A U] F) =
      f (U := U) (V := V) r • affineIdealSheafDualScalarChange (U := U) (V := V) I ((1 : A V) ⊗ₜ[A U] F)
    rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]

theorem affineIdealSheafDualRestriction_pairing (F : Module.Dual (A U) (I.ideal U)) (z : I.ideal U) :
    affineIdealSheafDualRestriction (U := U) (V := V) I F (affineIdealSheafRestriction (U := U) (V := V) I z) = f (U := U) (V := V) (F z) := by
  rw [← idealRestrictionEquiv_one_tmul (U := U) (V := V) I z]
  change flatIdealDualBaseChange (S := A V) (I.ideal U) ((1 : A V) ⊗ₜ[A U] F)
    (flatIdealBaseChange (S := A V) (I.ideal U) ((1 : A V) ⊗ₜ[A U] z)) = _
  rw [flatIdealDualBaseChange_tmul, one_mul]
  rfl

omit [IsLocallyNoetherian X] in
/-- A functional on the smaller affine ideal is determined by its values on
the genuine restricted original ideal sections. -/
theorem affineIdealSheafDual_eq_on_original (F G : Module.Dual (A V) (I.ideal V))
    (he : ∀ z : I.ideal U, F (affineIdealSheafRestriction (U := U) (V := V) I z) =
      G (affineIdealSheafRestriction (U := U) (V := V) I z)) : F = G := by
  let e := idealRestrictionEquiv (U := U) (V := V) I
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  induction y using TensorProduct.inductionOn with
  | tmul r z =>
    have hr : r ⊗ₜ[A U] z = r • ((1 : A V) ⊗ₜ[A U] z) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [hr, e.map_smul, F.map_smul, G.map_smul]
    change r • F (idealRestrictionEquiv (U := U) (V := V) I ((1 : A V) ⊗ₜ[A U] z)) =
      r • G (idealRestrictionEquiv (U := U) (V := V) I ((1 : A V) ⊗ₜ[A U] z))
    rw [idealRestrictionEquiv_one_tmul]
    exact congrArg (r • ·) (he z)
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]

end WP.AlgebraicGeometry.MarkedCurves
