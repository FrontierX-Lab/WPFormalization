import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackTensor
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenResidueSectionLift
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! The two-open Čech square uses the exact scalar extension of original
scheme-module sections, with no choices of local frames in its maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1
open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (h : g ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (M : X.Modules) (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev G := (affineGroundModuleSheafFunctor p).obj N

variable (U : Bool → X.Opens)

private abbrev V (b : Bool) : Y.Opens := g ⁻¹ᵁ U b

/-- Tensor extension on the actual paired open sections, before taking a kernel. -/
def actualGroundPullbackTwoOpenTensor :
    (K ⊗[R] ((F q M).obj.obj (op (U false)) × (F q M).obj.obj (op (U true)))) →ₗ[K]
      ((G p N).obj.obj (op (V g U false)) × (G p N).obj.obj (op (V g U true))) :=
  ((actualGroundPullbackSectionTensor q p g h M N e (U false)).prodMap
    (actualGroundPullbackSectionTensor q p g h M N e (U true))).comp
      (TensorProduct.prodRight R K K _ _).toLinearMap

@[simp] theorem actualGroundPullbackTwoOpenTensor_tmul (a : K)
    (z : (F q M).obj.obj (op (U false)) × (F q M).obj.obj (op (U true))) :
    actualGroundPullbackTwoOpenTensor q p g h M N e U (a ⊗ₜ[R] z) =
      (actualGroundPullbackSectionTensor q p g h M N e (U false) (a ⊗ₜ[R] z.1),
       actualGroundPullbackSectionTensor q p g h M N e (U true) (a ⊗ₜ[R] z.2)) := rfl

/-- Actual scalar extension sends the original two-open difference to the
difference on the actual pulled-back opens. -/
theorem actualGroundPullbackTwoOpenTensor_difference
    (z : K ⊗[R] ((F q M).obj.obj (op (U false)) × (F q M).obj.obj (op (U true)))) :
    actualGroundPullbackSectionTensor q p g h M N e (U false ⊓ U true)
        ((actualTwoOpenDifference (F q M) U).lTensor K z) =
      actualTwoOpenDifference (G p N) (V g U)
        (actualGroundPullbackTwoOpenTensor q p g h M N e U z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a z =>
      rw [LinearMap.lTensor_tmul, actualGroundPullbackTwoOpenTensor_tmul]
      let i₀ : U false ⊓ U true ≤ U false := inf_le_left
      let i₁ : U false ⊓ U true ≤ U true := inf_le_right
      let r₀ := ((F q M).obj.map (homOfLE i₀).op).hom
      let r₁ := ((F q M).obj.map (homOfLE i₁).op).hom
      let s₀ := ((G p N).obj.map ((Opens.map g.base).map (homOfLE i₀)).op).hom
      let s₁ := ((G p N).obj.map ((Opens.map g.base).map (homOfLE i₁)).op).hom
      change actualGroundPullbackSectionTensor q p g h M N e (U false ⊓ U true)
        (a ⊗ₜ[R] (r₁ z.2 - r₀ z.1)) =
          s₁ (actualGroundPullbackSectionTensor q p g h M N e (U true) (a ⊗ₜ[R] z.2)) -
            s₀ (actualGroundPullbackSectionTensor q p g h M N e (U false) (a ⊗ₜ[R] z.1))
      rw [tmul_sub, map_sub]
      exact congrArg₂ (· - ·)
        (actualGroundPullbackSectionTensor_restrict q p g h M N e i₁ (a ⊗ₜ[R] z.2))
        (actualGroundPullbackSectionTensor_restrict q p g h M N e i₀ (a ⊗ₜ[R] z.1))
  | add x y hx hy => simp only [map_add, hx, hy]

end WP.AlgebraicGeometry.MarkedCurves
