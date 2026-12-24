import Papers.WP.Proof.AlgebraicGeometry.AffineIdealSheafDualRestriction
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjRestrictionPullback
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! The projective scheme of the true defining ideal's dual on each original affine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X] (I : X.IdealSheafData)

private abbrev A (U : X.affineOpens) := Γ(X, U)
private abbrev D (U : X.affineOpens) := Module.Dual (A U) (I.ideal U)

/-- The affine model of the projective scheme of the actual original ideal's dual. -/
abbrev actualAffineIdealDualProj (U : X.affineOpens) : Scheme :=
  intrinsicSymmetricProj (A U) (D I U)

/-- Its actual coefficient projection. -/
abbrev actualAffineIdealDualProj_toBase (U : X.affineOpens) :
    actualAffineIdealDualProj I U ⟶ Spec (A U) :=
  intrinsicSymmetricProj_toBase (A U) (D I U)

/-- The actual dual ideal is finite over each affine coordinate ring. -/
theorem actualAffineIdealDual_finite (U : X.affineOpens) : Module.Finite (A U) (D I U) := by
  have : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  have : Module.FinitePresentation (A U) (I.ideal U) := Module.finitePresentation_of_finite _ _
  obtain ⟨n, _, f, _, hf, _⟩ := Module.FinitePresentation.exists_fin' (A U) (I.ideal U)
  exact Module.Finite.of_injective (f.lcomp (A U) (A U)) (LinearMap.lcomp_injective_of_surjective f hf)

variable {U V : X.affineOpens} (h : V ≤ U)

private abbrev localDualRestriction :
    D I U →ₛₗ[openCoefficientRestriction h] D I V :=
  let : Fact (V ≤ U) := ⟨h⟩
  affineIdealSheafDualRestriction (U := U) (V := V) I

/-- The original dual sections span the actual dual on the smaller affine open. -/
theorem affineIdealDualRestriction_span :
    Submodule.span (A V) (Set.range (localDualRestriction I h)) = ⊤ := by
  let : Fact (V ≤ U) := ⟨h⟩
  let : Algebra (A U) (A V) := (openCoefficientRestriction h).toAlgebra
  let e : A V ⊗[A U] D I U ≃ₗ[A V] D I V := affineIdealSheafDualScalarChange (U := U) (V := V) I
  let W := Submodule.span (A V) (Set.range (localDualRestriction I h))
  apply top_unique
  intro F hF
  clear hF
  obtain ⟨z, rfl⟩ := e.surjective F
  induction z using TensorProduct.inductionOn with
  | tmul r F =>
    have hr : r ⊗ₜ[A U] F = r • ((1 : A V) ⊗ₜ[A U] F) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    change e (r ⊗ₜ[A U] F) ∈ W
    rw [hr, e.map_smul]
    exact W.smul_mem r (Submodule.subset_span ⟨F, rfl⟩)
  | add y z hy hz => rw [map_add]; exact W.add_mem hy hz

/-- The literal map of projective schemes on a smaller affine open, induced
by restricting the original ideal and its actual dual. -/
def actualAffineIdealDualProj_restriction :
    actualAffineIdealDualProj I V ⟶ actualAffineIdealDualProj I U :=
  intrinsicSymmetricProjRestriction (openCoefficientRestriction h) (localDualRestriction I h)
    (affineIdealDualRestriction_span I h)

/-- Each actual restriction is the genuine Cartesian base change. -/
theorem actualAffineIdealDualProj_restriction_isPullback :
    IsPullback (actualAffineIdealDualProj_restriction I h) (actualAffineIdealDualProj_toBase I V)
      (actualAffineIdealDualProj_toBase I U) (Spec.map (X.presheaf.map (homOfLE h).op)) := by
  let : Fact (V ≤ U) := ⟨h⟩
  let : Algebra (A U) (A V) := (openCoefficientRestriction h).toAlgebra
  let e : A V ⊗[A U] D I U ≃ₗ[A V] D I V := affineIdealSheafDualScalarChange (U := U) (V := V) I
  exact intrinsicSymmetricProjRestriction_isPullback (localDualRestriction I h)
    (affineIdealDualRestriction_span I h) e (fun _ => rfl)

end WP.AlgebraicGeometry.MarkedCurves
