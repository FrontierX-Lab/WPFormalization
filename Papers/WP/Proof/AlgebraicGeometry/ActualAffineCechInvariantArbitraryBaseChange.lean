import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeSmoothDescent

/-! The actual invariant line commutes with arbitrary base change. The
comparison is checked after the same faithfully flat trivializing cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [Algebra A B] [Algebra A T]

private abbrev K (u : (B ⊗[A] B)ˣ) := LinearMap.ker (affineCechInvariantDifference u)

/-- The literal twisted unit after changing the base of the affine cover. -/
def affineCechUnitBaseChange (u : (B ⊗[A] B)ˣ) : ((T ⊗[A] B) ⊗[T] (T ⊗[A] B))ˣ :=
  Units.map (affineCechPairBaseChange A B T).toMonoidHom u

/-- The actual inclusion of base-changed invariant sections in the new cover
lands in its twisted invariant submodule, even for non-flat base change. -/
def affineCechInvariantKernel_baseChangeMap (u : (B ⊗[A] B)ˣ) :
    T ⊗[A] K u →ₗ[T] K (affineCechUnitBaseChange (T := T) u) := by
  let f := TensorProduct.AlgebraTensorModule.lTensor T T (K u).subtype
  let d := affineCechInvariantDifference (affineCechUnitBaseChange (T := T) u)
  have hzero : d.comp f = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t b
    have h := DFunLike.congr_fun (affineCechInvariantDifference_baseChange T u)
      (t ⊗ₜ[A] (b : B))
    change TensorProduct.AlgebraTensorModule.distribBaseChange A T B B
      (t ⊗ₜ[A] affineCechInvariantDifference u b) = d (t ⊗ₜ[A] (b : B)) at h
    change d (t ⊗ₜ[A] (b : B)) = 0
    rw [← h, LinearMap.mem_ker.mp b.property, tmul_zero, map_zero]
  exact f.codRestrict _ fun w => LinearMap.mem_ker.mpr (DFunLike.congr_fun hzero w)

/-- The comparison keeps the original coefficient on each pure tensor. -/
theorem affineCechInvariantKernel_baseChangeMap_tmul (u : (B ⊗[A] B)ˣ)
    (t : T) (b : K u) : (affineCechInvariantKernel_baseChangeMap u (t ⊗ₜ[A] b) : T ⊗[A] B) =
      t ⊗ₜ[A] (b : B) := rfl

variable [Module.FaithfullyFlat A B]

/-- The multiplication trivialization of the invariant line on the same
faithfully flat cover. -/
def affineCechInvariantKernel_coverFrame (u : (B ⊗[A] B)ˣ)
    (hdiag : affineLineCechDiagonal (u : B ⊗[A] B) = 1)
    (htriple : affineLineCech₁₂ (u : B ⊗[A] B) * affineLineCech₂₃ (u : B ⊗[A] B) =
      affineLineCech₁₃ (u : B ⊗[A] B)) : B ⊗[A] K u ≃ₗ[B] B :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (recoveredAffineLineOfCechUnit_invariantKernel u hdiag htriple).symm ≪≫ₗ
  recoveredAffineLineOfCechUnit_linearEquiv u hdiag htriple

/-- On the actual cover the trivialization is multiplication of coefficients. -/
@[simp] theorem affineCechInvariantKernel_coverFrame_tmul (u : (B ⊗[A] B)ˣ)
    (hdiag : affineLineCechDiagonal (u : B ⊗[A] B) = 1)
    (htriple : affineLineCech₁₂ (u : B ⊗[A] B) * affineLineCech₂₃ (u : B ⊗[A] B) =
      affineLineCech₁₃ (u : B ⊗[A] B)) (b : B) (x : K u) :
    affineCechInvariantKernel_coverFrame u hdiag htriple (b ⊗ₜ[A] x) = b * (x : B) := by
  let F := affineCechInvariantKernel_coverFrame u hdiag htriple
  have h1 : F ((1 : B) ⊗ₜ[A] x) = x := by
    change recoveredAffineLineOfCechUnit_linearEquiv u hdiag htriple
      ((1 : B) ⊗ₜ[A] (recoveredAffineLineOfCechUnit_invariantKernel u hdiag htriple).symm x) = _
    rw [recoveredAffineLineOfCechUnit_invariantKernel_one_tmul, LinearEquiv.apply_symm_apply]
  change F (b ⊗ₜ[A] x) = _
  rw [show b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) by simp [TensorProduct.smul_tmul'], map_smul, h1]
  rfl

local notation "BC" => T ⊗[A] B

set_option maxHeartbeats 1200000 in
-- The kernel checks two dependent tensor equivalences with three scalar actions.
/-- For a normalized transition, the comparison of the two literal
invariant submodules is bijective. The test after tensoring uses the
original multiplication frame on both affine covers. -/
theorem affineCechInvariantKernel_baseChangeMap_bijective (u : (B ⊗[A] B)ˣ)
    (hdiag : affineLineCechDiagonal (u : B ⊗[A] B) = 1)
    (htriple : affineLineCech₁₂ (u : B ⊗[A] B) * affineLineCech₂₃ (u : B ⊗[A] B) =
      affineLineCech₁₃ (u : B ⊗[A] B))
    (hdiagT : affineLineCechDiagonal
      ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC) = 1)
    (htripleT :
      affineLineCech₁₂ ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC) *
        affineLineCech₂₃ ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC) =
        affineLineCech₁₃ ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC)) :
    Function.Bijective (affineCechInvariantKernel_baseChangeMap (T := T) u) := by
  let U := BC
  let : Algebra B U := Algebra.TensorProduct.rightAlgebra
  let : IsScalarTower A B U := Algebra.TensorProduct.right_isScalarTower
  let : Module.FaithfullyFlat T U := inferInstance
  let f := affineCechInvariantKernel_baseChangeMap (T := T) u
  let uT := affineCechUnitBaseChange (T := T) u
  let old := affineCechInvariantKernel_coverFrame u hdiag htriple
  let new := affineCechInvariantKernel_coverFrame uT hdiagT htripleT
  let e : U ⊗[T] (T ⊗[A] K u) ≃ₗ[U] U :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U (K u) ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B U U (K u)).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl U U) old ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid B U U
  have he : new.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor U U f) =
      e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c w
    let : Module T U := inferInstance
    let g :=
      (new.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor U U f)).restrictScalars T
    have h (c : U) : g.comp
          (TensorProduct.mk T U (T ⊗[A] K u) c) =
        (e.toLinearMap.restrictScalars T).comp (TensorProduct.mk T U (T ⊗[A] K u) c) := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro t b
      change new (c ⊗ₜ[T] f (t ⊗ₜ[A] b)) = e (c ⊗ₜ[T] (t ⊗ₜ[A] b))
      simp only [new, f, e, old, affineCechInvariantKernel_coverFrame_tmul,
        affineCechInvariantKernel_baseChangeMap_tmul, LinearEquiv.trans_apply,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
        TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
        TensorProduct.AlgebraTensorModule.rid_tmul]
      change c * (t ⊗ₜ[A] (b : B)) = (1 * (b : B)) • (t • c)
      rw [one_mul]
      rw [Algebra.smul_def (b : B), Algebra.smul_def t]
      rw [show (t ⊗ₜ[A] (b : B)) = (algebraMap T U t) * (algebraMap B U (b : B)) by
        change (t ⊗ₜ[A] (b : B)) = (t ⊗ₜ[A] (1 : B)) * ((1 : T) ⊗ₜ[A] (b : B))
        simp [Algebra.TensorProduct.tmul_mul_tmul]]
      ac_rfl
    exact DFunLike.congr_fun (h c) w
  apply (Module.FaithfullyFlat.lTensor_bijective_iff_bijective T U f).mp
  have hcomp : Function.Bijective (new ∘ (TensorProduct.AlgebraTensorModule.lTensor U U f)) :=
    by
      change Function.Bijective
        ⇑(new.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor U U f))
      rw [he]
      exact e.bijective
  exact Function.Bijective.of_comp_left hcomp new.injective

/-- Arbitrary scalar extension of the descended affine line is the
actual line of the changed transition unit. -/
def recoveredAffineLineOfCechUnit_arbitraryBaseChange (u : (B ⊗[A] B)ˣ)
    (hdiag : affineLineCechDiagonal (u : B ⊗[A] B) = 1)
    (htriple : affineLineCech₁₂ (u : B ⊗[A] B) * affineLineCech₂₃ (u : B ⊗[A] B) =
      affineLineCech₁₃ (u : B ⊗[A] B))
    (hdiagT : affineLineCechDiagonal
      ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC) = 1)
    (htripleT :
      affineLineCech₁₂ ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC) *
        affineLineCech₂₃ ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC) =
        affineLineCech₁₃ ((affineCechUnitBaseChange (T := T) u).val : BC ⊗[T] BC)) :
    T ⊗[A] recoveredAffineLineOfCechUnit u hdiag htriple ≃ₗ[T]
      recoveredAffineLineOfCechUnit (affineCechUnitBaseChange (T := T) u) hdiagT htripleT :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T)
    (recoveredAffineLineOfCechUnit_invariantKernel u hdiag htriple) ≪≫ₗ
  LinearEquiv.ofBijective _
    (affineCechInvariantKernel_baseChangeMap_bijective u hdiag htriple hdiagT htripleT) ≪≫ₗ
  (recoveredAffineLineOfCechUnit_invariantKernel _ hdiagT htripleT).symm

end WP.AlgebraicGeometry
