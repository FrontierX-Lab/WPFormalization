import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeModuleAdditiveExact

/-!
# Module kernels from sectionwise exactness

The lifts of sections through a monomorphism are unique. This forces
linearity and compatibility with every restriction, also on an over-site.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace WP.NefFoundations.NativeCuts

variable {D : Type} [Category.{0} D] {J : GrothendieckTopology D}
    {R : Sheaf J RingCat.{0}} {A B C : SheafOfModules.{0} R}
    (f : A ⟶ B) (g : B ⟶ C)

/-- Construct the universal kernel in actual module sheaves using
pointwise lifting, without an exactness assertion on section cokernels. -/
def sectionKernel (w : f ≫ g = 0)
    (hi : ∀ U : Dᵒᵖ, Function.Injective (f.val.app U))
    (he : ∀ (U : Dᵒᵖ) (y : B.val.obj U), g.val.app U y = 0 → ∃ x, f.val.app U x = y) :
    IsLimit (KernelFork.ofι f w) := by
  classical
  let hf : Mono f := by
    constructor
    intro Z k l h
    ext U x
    apply hi U
    exact congrArg (fun u => u.val.app U x) h
  refine KernelFork.IsLimit.ofι' f w ?_
  intro Z k hk
  have h (U : Dᵒᵖ) (x : Z.val.obj U) : g.val.app U (k.val.app U x) = 0 :=
    congrArg (fun u => u.val.app U x) hk
  choose a ha using fun U x => he U _ (h U x)
  let L (U : Dᵒᵖ) : Z.val.obj U ⟶ A.val.obj U := ModuleCat.ofHom
    { toFun := a U
      map_add' := by
        intro x y
        apply hi U
        rw [ha, map_add, map_add, ha, ha]
      map_smul' := by
        intro r x
        apply hi U
        change f.val.app U (a U (r • x)) = f.val.app U (r • a U x)
        rw [ha, map_smul, map_smul, ha] }
  have hn (U V : Dᵒᵖ) (i : U ⟶ V) (x : Z.val.obj U) :
      a V (Z.val.map i x) = A.val.map i (a U x) := by
    apply hi V
    exact (ha V _).trans ((PresheafOfModules.naturality_apply k.val i x).trans
      ((congrArg (B.val.map i) (ha U x).symm).trans
        (PresheafOfModules.naturality_apply f.val i (a U x)).symm))
  let t : Z ⟶ A :=
    { val.app := L
      val.naturality := by
        intro U V i
        ext x
        exact hn U V i x }
  refine ⟨t, ?_⟩
  ext U x
  exact ha U x

end WP.NefFoundations.NativeCuts
