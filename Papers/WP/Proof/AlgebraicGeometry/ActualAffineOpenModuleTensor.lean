import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOpenSectionAdjunction
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModulePullbackSections
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Scalar extension of the original sections on genuine affine opens. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {U : X.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
  (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
  (e : (Scheme.Modules.pullback f).obj M ⟶ N) [IsIso e]

private abbrev A := Γ(X,U)
private abbrev B := Γ(Y,f ⁻¹ᵁ U)
private abbrev i := f.app U
private abbrev G (A : CommRingCat.{0}) := moduleSpecΓFunctor (R := A)
private abbrev Mₐ := actualAffineOpenChartModule hU M
private abbrev Nᵦ := actualAffineOpenChartModule hV N

/-- On an actual affine open and its actual affine preimage, the genuine
sections of the pulled-back quasi-coherent module are the tensor extension
along the original coefficient ring homomorphism. -/
def actualAffineOpenModuleTensorEquiv :
    let : Algebra (A (U := U)) (B f (U := U)) := (i f (U := U)).hom.toAlgebra
    (B f (U := U) ⊗[A (U := U)] Γ(M,U)) ≃ₗ[B f (U := U)] Γ(N,f ⁻¹ᵁ U) := by
  let : Algebra (A (U := U)) (B f (U := U)) := (i f (U := U)).hom.toAlgebra
  let a := actualAffineOpenChartSectionsEquiv hU M
  let b := actualAffineOpenChartSectionsEquiv hV N
  let v := actualAffineOpenModuleChartAdjoint f hU hV M N e
  exact (AlgebraTensorModule.congr (LinearEquiv.refl (B f (U := U)) _) a.symm).trans <|
    (actualAffineModulePullbackSectionsIso (i f (U := U)) (Mₐ hU M)).toLinearEquiv.trans <|
      ((G (B f (U := U))).mapIso (asIso v)).toLinearEquiv.trans b

/-- On the tensor unit, this affine comparison is the original adjunction
map on the literal open sections. -/
theorem actualAffineOpenModuleTensorEquiv_one_tmul (s : Γ(M,U)) :
    let : Algebra (A (U := U)) (B f (U := U)) := (i f (U := U)).hom.toAlgebra
    actualAffineOpenModuleTensorEquiv f hU hV M N e ((1 : B f (U := U)) ⊗ₜ[A (U := U)] s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N e).app U s := by
  let : Algebra (A (U := U)) (B f (U := U)) := (i f (U := U)).hom.toAlgebra
  let a := actualAffineOpenChartSectionsEquiv hU M
  let b := actualAffineOpenChartSectionsEquiv hV N
  let v := actualAffineOpenModuleChartAdjoint f hU hV M N e
  let S := (G (A (U := U))).obj (Mₐ hU M)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (i f (U := U)))
  let w := actualAffineModulePullbackSectionsIso (i f (U := U)) (Mₐ hU M)
  let z := a.symm s
  have hv := actualAffineModulePullbackSectionsIso_unit (i f (U := U)) (Mₐ hU M) z
  have ht := actualAffineOpenModuleChartAdjoint_top f hU hV M N e z
  change b ((adj.homEquiv _ _ v).app ⊤ z) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N e).app U (a z) at ht
  change b ((G (B f (U := U))).map v
      (w.hom ((ModuleCat.extendRestrictScalarsAdj (i f (U := U)).hom).unit.app S z))) = _
  rw [hv]
  have he :
      ((G (B f (U := U))).map v)
        (((G (A (U := U))).map (adj.unit.app (Mₐ hU M)) ≫
          (affinePushforwardGlobalSectionsIso (i f (U := U))).hom.app _) z) =
      (adj.homEquiv _ _ v).app ⊤ z := by
    rw [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app]
    rfl
  rw [he, ht, a.apply_symm_apply]

end WP.AlgebraicGeometry.MarkedCurves
