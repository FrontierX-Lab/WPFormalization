import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingSchemeIso

/-! The true affine-base section-ring maps preserve iterated scalar change
with the exact coefficient pullbacks of the original line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  {X Y Z : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
  (p : Y ⟶ Spec (CommRingCat.of S)) (r : Z ⟶ Spec (CommRingCat.of T))
  (f : Y ⟶ X) (g : Z ⟶ Y)
  (h₁ : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  (h₂ : IsPullback g r p (Spec.map (CommRingCat.ofHom (algebraMap S T))))
  (h₀ : IsPullback (g ≫ f) r q (Spec.map (CommRingCat.ofHom (algebraMap R T))))
  {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev O₁ (i : ι) := f ⁻¹ᵁ O i
private abbrev u₁ (i j : ι) := actualZariskiGluedLine_restrictTransition O u f i j
private abbrev A := actualAffineSectionRing q O u

attribute [local instance] Algebra.TensorProduct.rightAlgebra

set_option maxHeartbeats 800000 in
-- Iterated coefficients use both actual base actions.
/-- The canonical ground-algebra map for two original affine Cartesian
changes equals the direct composite after the usual tensor cancellation. -/
theorem actualAffineSectionRing_tensorMap_comp :
    ((actualAffineSectionRing_tensorMap p (O₁ f O) (u₁ f O u) r g h₂).comp
      (Algebra.TensorProduct.map (AlgHom.id T T)
        (actualAffineSectionRing_tensorMap q O u p f h₁))).comp
      (Algebra.TensorProduct.cancelBaseChange R S T T (A q O u)).symm.toAlgHom =
      actualAffineSectionRing_tensorMap q O u r (g ≫ f) h₀ := by
  let t₁ := actualAffineSectionRing_tensorMap q O u p f h₁
  let t₂ := actualAffineSectionRing_tensorMap p (O₁ f O) (u₁ f O u) r g h₂
  let t₀ := actualAffineSectionRing_tensorMap q O u r (g ≫ f) h₀
  let P := (t₂.comp (Algebra.TensorProduct.map (AlgHom.id T T) t₁)).comp
    (Algebra.TensorProduct.cancelBaseChange R S T T (A q O u)).symm.toAlgHom
  change P = t₀
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    unfold P
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
      AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change actualAffineSectionRing_tensorMap p (O₁ f O) (u₁ f O u) r g h₂
        (a ⊗ₜ[S] actualAffineSectionRing_tensorMap q O u p f h₁ ((1 : S) ⊗ₜ[R] b)) =
      actualAffineSectionRing_tensorMap q O u r (g ≫ f) h₀ (a ⊗ₜ[R] b)
    rw [actualAffineSectionRing_tensorMap_tmul q O u p f h₁, one_smul,
      actualAffineSectionRing_tensorMap_tmul, actualAffineSectionRing_tensorMap_tmul]
    exact congrArg (a • ·)
      (RingHom.congr_fun (actualZariskiLineSectionRing_pullback_comp O u f g) b)

end WP.AlgebraicGeometry.MarkedCurves
