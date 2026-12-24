import Papers.WP.Proof.Geometry.ActualModuleHomSheafCurrying
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! Detect genuine fixed-section multiplication on the original open basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.Geometry.ModuleHomSheaf

variable (X : Scheme.{0}) (A B D : X.Modules)
  (μ : ∀ U : X.Opens, Γ(A, U) →ₗ[Γ(X, U)] (Γ(B, U) →ₗ[Γ(X, U)] Γ(D, U)))
  (hμ : ∀ {U V : X.Opens} (h : V ≤ U) (a : Γ(A, U)) (b : Γ(B, U)),
    D.presheaf.map (homOfLE h).op (μ U a b) =
      μ V (A.presheaf.map (homOfLE h).op a) (B.presheaf.map (homOfLE h).op b))

set_option maxRecDepth 3100 in
set_option maxHeartbeats 3900000 in
-- Read the original fixed-section products under the actual equivalence of open schemes.
/-- Bijectivity on the images of a genuine basis gives an isomorphism
of the original sheaves on the same framed open. -/
theorem actualBilinearSectionLeft_isIso_of_openRefinement (U : X.Opens) (a : Γ(A, U))
    {ι : Type} (W : ι → U.toScheme.Opens) (hBasis : Opens.IsBasis (Set.range W))
    (hRestriction : ∀ i,
      let V := U.ι ''ᵁ W i
      let hV := U.ι_image_le (W i)
      Function.Bijective (fun x : Γ(B, V) => μ V (A.presheaf.map (homOfLE hV).op a) x)) :
    IsIso (actualBilinearSectionLeft X A B D μ hμ U a) := by
  let m := actualBilinearSectionLeft X A B D μ hμ U a
  let E := Scheme.Modules.overEquiv U
  let f := E.functor.map m
  have hf : IsIso ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map f) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hBasis
    intro i
    let V := U.ι ''ᵁ W i
    let hV : V ≤ U := U.ι_image_le (W i)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let f₀ : Γ(B, V) → Γ(D, V) := fun b =>
      m.val.app (op (Over.mk (homOfLE hV))) b
    let g₀ : Γ(B, V) → Γ(D, V) := fun b =>
      μ V (A.presheaf.map (homOfLE hV).op a) b
    have hEval : f₀ = g₀ := by
      funext b
      exact actualBilinearSectionLeft_app X A B D μ hμ U a (op (Over.mk (homOfLE hV))) b
    have hBij : Function.Bijective g₀ := hRestriction i
    change Function.Bijective f₀
    exact hEval.symm ▸ hBij
  have hp : IsIso ((Scheme.Modules.toPresheaf U.toScheme).map f) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map
      ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map f))
    infer_instance
  have : IsIso f := isIso_of_reflects_iso _ (Scheme.Modules.toPresheaf U.toScheme)
  exact isIso_of_reflects_iso m E.functor

end WP.Geometry.ModuleHomSheaf
