import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLineGeneric
import Mathlib.RingTheory.RingHom.Unramified

/-! The unramified algebra of a finite cover survives localization of the parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {U S D H : Type} [CommRing U] [CommRing S] [CommRing D] [CommRing H]
    [Algebra U S] [Algebra U D] [Algebra U H] [Algebra D H] [Algebra S H]
    [IsScalarTower U D H] [IsScalarTower U S H]
    (M : Submonoid U) [IsLocalization (Algebra.algebraMapSubmonoid D M) H]

variable {P W : Type} [CommRing P] [CommRing W] [Algebra P W] [Algebra P U] [Algebra P S]
    [IsScalarTower P U S]

local notation "oldTarget" => U ⊗[P] W
local notation "newTarget" => S ⊗[P] W

include M

set_option maxHeartbeats 1000000 in
-- Check both actions on the two tensor factors.
theorem unramified_tensor [Algebra (oldTarget) D] [IsScalarTower U (oldTarget) D]
    [Algebra.FormallyUnramified (oldTarget) D] :
    ∃ _ : Algebra (newTarget) H, IsScalarTower S (newTarget) H ∧
      Algebra.FormallyUnramified (newTarget) H ∧
      ∀ z : W, algebraMap (newTarget) H (1 ⊗ₜ[P] z) =
        algebraMap D H (algebraMap (oldTarget) D (1 ⊗ₜ[P] z)) := by
  let _ : Algebra P H := .compHom _ (algebraMap P U)
  let _ : IsScalarTower P U H := .of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower P S H := .to₁₃₄ _ U _ _
  let _ : Algebra (oldTarget) H := .compHom _ (algebraMap (oldTarget) D)
  let _ : IsScalarTower (oldTarget) D H := .of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower U (oldTarget) H := .to₁₂₄ _ _ D _
  let _ : IsScalarTower P (oldTarget) H := .to₁₃₄ _ U _ _
  let w : W →ₐ[P] H :=
    (IsScalarTower.toAlgHom P (oldTarget) H).comp Algebra.TensorProduct.includeRight
  let f : (newTarget) →ₐ[S] H := Algebra.TensorProduct.lift (Algebra.ofId S H) w
    fun _ _ => Commute.all _ _
  let a := f.toRingHom.toAlgebra
  let _ : IsScalarTower S (newTarget) H := .of_algebraMap_eq fun x => (f.commutes x).symm
  have he (z : W) : f (1 ⊗ₜ[P] z) = w z := by
    unfold f
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  refine ⟨a,inferInstance,?_,he⟩
  have hr : Algebra.FormallyUnramified D H :=
    Algebra.FormallyUnramified.of_isLocalization (Algebra.algebraMapSubmonoid D M)
  have hh := Algebra.FormallyUnramified.comp (oldTarget) D H
  let i := Algebra.TensorProduct.map (IsScalarTower.toAlgHom P U S) (AlgHom.id P W)
  have hf : f.toRingHom.comp i.toRingHom = algebraMap (oldTarget) H := by
    apply RingHom.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul u z =>
      change f (i (u ⊗ₜ[P] z)) = _
      rw [show u ⊗ₜ[P] z = algebraMap U (oldTarget) u * (1 ⊗ₜ[P] z) by
        change (u ⊗ₜ[P] z) = (u ⊗ₜ[P] 1) * _
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul],
        map_mul, map_mul, map_mul]
      congr 1
      · change f (i (u ⊗ₜ[P] 1)) = _
        unfold i
        rw [Algebra.TensorProduct.map_tmul, map_one]
        change f (algebraMap S (newTarget) (algebraMap U S u)) = _
        rw [f.commutes,← IsScalarTower.algebraMap_apply U S H,
          ← IsScalarTower.algebraMap_apply U (oldTarget) H]
      · unfold i
        rw [Algebra.TensorProduct.map_tmul,map_one]
        exact he z
  rw [← RingHom.formallyUnramified_algebraMap]
  apply RingHom.FormallyUnramified.of_comp (f := i.toRingHom)
  change (f.toRingHom.comp i.toRingHom).FormallyUnramified
  rw [hf]
  exact RingHom.formallyUnramified_algebraMap.mpr hh

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
