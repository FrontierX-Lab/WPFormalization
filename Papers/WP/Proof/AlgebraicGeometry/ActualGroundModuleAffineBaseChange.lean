import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOpenModuleTensor
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleScalarTensor
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackTensor
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange

/-! Arbitrary scalar change of the genuine original quasi-coherent sections
on each actual affine open, with the exact adjunction comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

@[instance_reducible]
private def groundSectionModule {R : Type} [CommRing R] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules) (U : X.Opens) :
    Module Γ(X, U) (((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U)) :=
  inferInstanceAs (Module Γ(X, U) Γ(M, U))

set_option maxHeartbeats 1250000 in
-- The selected ring structures are those of the actual affine pushout.
/-- On an actual affine open, the canonical section tensor comparison is
bijective for the Cartesian pullback of the original quasi-coherent module,
including arbitrary nonflat ground scalar extension. -/
theorem actualGroundPullbackSectionTensor_bijective_of_affine
    {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    {X Y : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)}
    {g : Y ⟶ X} (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
    (e : (Scheme.Modules.pullback g).obj M ⟶ N) [IsIso e]
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Bijective (actualGroundPullbackSectionTensor q p g H.w M N e U) := by
  let V := g ⁻¹ᵁ U
  let : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hV : IsAffineOpen V := hU.preimage g
  let A := Γ(X,U)
  let B := Γ(Y,V)
  let c := affineGroundConstants q U
  let d := affineGroundConstants p V
  let f := g.app U
  let : Algebra R A := c.hom.toAlgebra
  let : Algebra K B := d.hom.toAlgebra
  let : Algebra A B := f.hom.toAlgebra
  let : Algebra R B := (f.hom.comp c.hom).toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let F := ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U)
  let : Module A F := groundSectionModule q M U
  let : IsScalarTower R A F := IsScalarTower.of_algebraMap_smul fun r s =>
    (affineGroundModuleSheafFunctor_smul q M U r s).symm
  let η := affineSectionTensorEquiv H U hU
  let ηA : (A ⊗[R] K) ≃ₐ[A] B :=
    { __ := (Algebra.TensorProduct.comm R A K).toRingEquiv.trans η.toRingEquiv
      commutes' := fun r => by
        change η ((1 : K) ⊗ₜ[R] r) = f r
        rw [affineSectionTensorEquiv_tmul, map_one, one_mul] }
  let α := actualAffineModuleScalarTensorEquiv (W := F) ηA
  let β := actualAffineOpenModuleTensorEquiv g hU hV M N e
  let γ := actualGroundPullbackSectionTensor q p g H.w M N e U
  have hg : ∀ z : K ⊗[R] F, γ z = β (α z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a s =>
      have hr : ηA ((1 : A) ⊗ₜ[R] a) = d a := by
        change η (a ⊗ₜ[R] (1 : A)) = d a
        rw [affineSectionTensorEquiv_tmul, map_one, mul_one]
      rw [actualAffineModuleScalarTensorEquiv_tmul,hr,actualGroundPullbackSectionTensor_tmul]
      have ht : (d a) ⊗ₜ[A] (show Γ(M,U) from s) =
          (d a) • ((1 : B) ⊗ₜ[A] (show Γ(M,U) from s)) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [ht, map_smul, actualAffineOpenModuleTensorEquiv_one_tmul,
        affineGroundModuleSheafFunctor_smul]
      rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  rw [show ⇑γ = β ∘ α from funext hg]
  exact β.bijective.comp α.bijective

end WP.AlgebraicGeometry.MarkedCurves
