import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeDifferentialScalarChange

/-! Arbitrary change of the relative ground preserves the transition
unit between the original two node frames on their actual common chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KaehlerDifferential TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R C D B : Type} [CommRing R] [CommRing C] [CommRing D] [CommRing B] [Algebra R B]
  (L : ActualAffineRelativeNodeChartMaps R C B) (M : ActualAffineRelativeNodeChartMaps R D B)
  (S : Type) [CommRing S] [Algebra R S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

set_option maxHeartbeats 1000000 in
-- The changed common affine chart carries three scalar actions on Kähler modules.
/-- The old frame unit maps to the literal transition unit of the two
actual scalar-extended node charts, even after non-flat base change. -/
theorem ActualAffineRelativeNodeChartMaps.frameUnit_baseChange :
    Units.map (Algebra.TensorProduct.includeRight (R := R) (A := S)).toMonoidHom
      (L.frameUnit M) = (L.baseChange S).frameUnit (M.baseChange S) := by
  let T := S ⊗[R] B
  let ρ : B →ₐ[R] T := Algebra.TensorProduct.includeRight
  let LT := L.baseChange S
  let MT := M.baseChange S
  let ψ := actualAffineNodeDifferentialFrame LT
  let χ := actualAffineNodeDifferentialFrame MT
  let scalar := KaehlerDifferential.map R S B T
  let a : T := ρ (L.frameUnit M : B)
  let b : T := (LT.frameUnit MT : T)
  let f : T →ₗ[T] T := LinearMap.mulLeft T a
  let g : T →ₗ[T] T := LinearMap.mulLeft T b
  have h₀ (ω : Ω[B⁄R]) : f (ψ (scalar ω)) = g (ψ (scalar ω)) := by
    have hL : ψ (scalar ω) = ρ (actualAffineNodeDifferentialFrame L ω) :=
      actualAffineNodeDifferentialFrame_baseChange L S ω
    have hM : χ (scalar ω) = ρ (actualAffineNodeDifferentialFrame M ω) :=
      actualAffineNodeDifferentialFrame_baseChange M S ω
    change a * ψ (scalar ω) = b * ψ (scalar ω)
    calc
      _ = ρ ((L.frameUnit M : B) * actualAffineNodeDifferentialFrame L ω) := by
        rw [hL, map_mul]
      _ = ρ (actualAffineNodeDifferentialFrame M ω) := congrArg ρ
        (actualAffineNodeDifferentialFrame_changeFrame L M ω).symm
      _ = χ (scalar ω) := hM.symm
      _ = _ := actualAffineNodeDifferentialFrame_changeFrame LT MT (scalar ω)
  have h₁ : f.comp ψ = g.comp ψ := by
    apply LinearMap.ext
    intro ω
    let e := KaehlerDifferential.tensorKaehlerEquivBase R S B T
    obtain ⟨z, rfl⟩ := e.surjective ω
    induction z using TensorProduct.inductionOn with
    | tmul s w =>
      rw [show e (s ⊗ₜ[R] w) = s • scalar w from
        KaehlerDifferential.tensorKaehlerEquivBase_tmul R S B T s w]
      rw [← IsScalarTower.algebraMap_smul T s (scalar w), map_smul, map_smul]
      exact congrArg ((algebraMap S T s) • ·) (h₀ w)
    | add w v hw hv => simp only [map_add, hw, hv]
  have hfg := actualAffineNodeDifferentialFrame_comp_injective LT (.refl T T) h₁
  have h := DFunLike.congr_fun hfg (1 : T)
  apply Units.ext
  change a = b
  change a * 1 = b * 1 at h
  simpa only [mul_one] using h

end WP.AlgebraicGeometry.UniversalSmoothing
