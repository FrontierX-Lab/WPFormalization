import Papers.WP.Proof.Geometry.LocallyFreeModuleHomSheaf

/-! Currying a natural bilinear operation on the actual sections of three
module sheaves, using their original Hom sheaves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.Geometry.ModuleHomSheaf

variable (X : Scheme.{0}) (A B D M : X.Modules)
  (μ : ∀ U : X.Opens, Γ(A, U) →ₗ[Γ(X, U)] (Γ(B, U) →ₗ[Γ(X, U)] Γ(D, U)))
  (hμ : ∀ {U V : X.Opens} (h : V ≤ U) (a : Γ(A, U)) (b : Γ(B, U)),
    D.presheaf.map (homOfLE h).op (μ U a b) =
      μ V (A.presheaf.map (homOfLE h).op a) (B.presheaf.map (homOfLE h).op b))

include hμ

set_option maxRecDepth 2550 in
set_option maxHeartbeats 2650000 in
private def curryValue {U V : X.Opens} (i : V ≤ U) (t : HomSection X D M U) (a : Γ(A, V)) :
    HomSection X B M V where
  val.app W := by
    let W₀ := W.unop.left
    let W₁ : (Over U)ᵒᵖ := op (Over.mk (W.unop.hom ≫ homOfLE i))
    exact ModuleCat.ofHom ((t.val.app W₁).hom.comp (μ W₀ (A.presheaf.map W.unop.hom.op a)))
  val.naturality := by
    intro V₀ W₀ f
    ext b
    let V₁ : (Over U)ᵒᵖ := op (Over.mk (V₀.unop.hom ≫ homOfLE i))
    let W₁ : (Over U)ᵒᵖ := op (Over.mk (W₀.unop.hom ≫ homOfLE i))
    let g₀ : W₁.unop ⟶ V₁.unop := Over.homMk f.unop.left (by apply Subsingleton.elim)
    let g : V₁ ⟶ W₁ := g₀.op
    let r := f.unop.left.op
    let a₀ := A.presheaf.map V₀.unop.hom.op a
    let t₀ := μ V₀.unop.left a₀ b
    have hA : A.presheaf.map W₀.unop.hom.op a = A.presheaf.map r a₀ := by
      have hEqual : V₀.unop.hom.op ≫ r = W₀.unop.hom.op := Subsingleton.elim _ _
      rw [← A.presheaf.map_comp_apply, hEqual]
    have hD : D.presheaf.map r t₀ =
        μ W₀.unop.left (A.presheaf.map r a₀) (B.presheaf.map r b) :=
      hμ f.unop.left.le a₀ b
    change t.val.app W₁ (μ W₀.unop.left (A.presheaf.map W₀.unop.hom.op a) (B.presheaf.map r b)) =
      M.presheaf.map r (t.val.app V₁ t₀)
    rw [hA, ← hD]
    exact PresheafOfModules.naturality_apply t.val g t₀

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3500000 in
private def currySection {U : X.Opens} (t : HomSection X D M U) :
    HomSection X A (homSheaf X B M) U where
  val.app V := ModuleCat.ofHom
    { toFun := curryValue X A B D M μ hμ V.unop.hom.le t
      map_add' := by
        intro a a'
        change curryValue X A B D M μ hμ V.unop.hom.le t (a + a') =
          curryValue X A B D M μ hμ V.unop.hom.le t a +
            curryValue X A B D M μ hμ V.unop.hom.le t a'
        ext W b
        let W₁ : (Over U)ᵒᵖ := op (Over.mk (W.unop.hom ≫ V.unop.hom))
        let W₀ := W.unop.left
        let r := W.unop.hom.op
        change t.val.app W₁ (μ W₀ (A.presheaf.map r (a + a')) b) =
          t.val.app W₁ (μ W₀ (A.presheaf.map r a) b) +
            t.val.app W₁ (μ W₀ (A.presheaf.map r a') b)
        rw [map_add, LinearMap.map_add, LinearMap.add_apply, map_add]
      map_smul' := by
        intro a x
        let s : Γ(X, V.unop.left) := a
        let y : Γ(A, V.unop.left) := x
        change curryValue X A B D M μ hμ V.unop.hom.le t (s • y) =
          s • curryValue X A B D M μ hμ V.unop.hom.le t y
        ext W b
        let W₁ : (Over U)ᵒᵖ := op (Over.mk (W.unop.hom ≫ V.unop.hom))
        let W₀ := W.unop.left
        let r := W.unop.hom.op
        let b₀ : Γ(B, W₀) := b
        let T : Γ(D, W₀) →ₗ[Γ(X, W₀)] Γ(M, W₀) := (t.val.app W₁).hom
        change T (μ W₀ (A.presheaf.map r (s • y)) b₀) =
          X.presheaf.map r s • T (μ W₀ (A.presheaf.map r y) b₀)
        rw [A.map_smul W.unop.hom s y, (μ W₀).map_smul, LinearMap.smul_apply, T.map_smul] }
  val.naturality := by
    intro V W f
    ext a
    change curryValue X A B D M μ hμ W.unop.hom.le t (A.presheaf.map f.unop.left.op a) =
      restrict X B M f.unop.left.le (curryValue X A B D M μ hμ V.unop.hom.le t a)
    ext Z b
    let W₁ : (Over U)ᵒᵖ := op (Over.mk (Z.unop.hom ≫ W.unop.hom))
    let r := f.unop.left.op
    let s := Z.unop.hom.op
    let t' := (Z.unop.hom ≫ f.unop.left).op
    change t.val.app W₁ (μ Z.unop.left (A.presheaf.map s (A.presheaf.map r a)) b) =
      t.val.app W₁ (μ Z.unop.left (A.presheaf.map t' a) b)
    rw [← A.presheaf.map_comp_apply] <;> rfl

set_option maxRecDepth 3250 in
set_option maxHeartbeats 3750000 in
-- Curry using the original evaluation at each actual subopen, with no choice of local frame.
/-- An actual natural bilinear multiplication in sections supplies the
curried morphism of the original Hom sheaves. -/
def actualBilinearSectionCurry : homSheaf X D M ⟶ homSheaf X A (homSheaf X B M) where
  val.app U := ModuleCat.ofHom
    { toFun := currySection X A B D M μ hμ
      map_add' := by
        intro f g
        change currySection X A B D M μ hμ (f + g) =
          currySection X A B D M μ hμ f + currySection X A B D M μ hμ g
        ext V a
        change curryValue X A B D M μ hμ V.unop.hom.le (f + g) a =
          curryValue X A B D M μ hμ V.unop.hom.le f a +
            curryValue X A B D M μ hμ V.unop.hom.le g a
        ext W b
        rfl
      map_smul' := by
        intro r f
        change currySection X A B D M μ hμ (r • f) = r • currySection X A B D M μ hμ f
        ext V a
        change curryValue X A B D M μ hμ V.unop.hom.le (r • f) a =
          X.presheaf.map V.unop.hom.op r • curryValue X A B D M μ hμ V.unop.hom.le f a
        ext W b
        let W₁ : (Over U.unop)ᵒᵖ := op (Over.mk (W.unop.hom ≫ V.unop.hom))
        let x := f.val.app W₁ (μ W.unop.left (A.presheaf.map W.unop.hom.op a) b)
        change X.presheaf.map (W.unop.hom ≫ V.unop.hom).op r • x =
          X.presheaf.map W.unop.hom.op (X.presheaf.map V.unop.hom.op r) • x
        rw [op_comp, X.presheaf.map_comp_apply] }
  val.naturality := by
    intro U V k
    ext f
    change currySection X A B D M μ hμ (restrict X D M k.unop.le f) =
      restrict X A (homSheaf X B M) k.unop.le (currySection X A B D M μ hμ f)
    ext W a
    change curryValue X A B D M μ hμ W.unop.hom.le (restrict X D M k.unop.le f) a =
      curryValue X A B D M μ hμ (W.unop.hom ≫ homOfLE k.unop.le).le f a
    ext Z b
    rfl

/-- Fixing an actual section in the first slot gives the genuine
module map of the second slot into the product on the same open. -/
def actualBilinearSectionLeft (U : X.Opens) (a : Γ(A, U)) : B.over U ⟶ D.over U :=
  curryValue X A B D D μ hμ le_rfl (𝟙 (D.over U)) a

/-- The original left section map uses the original restriction of its fixed section. -/
theorem actualBilinearSectionLeft_app (U : X.Opens) (a : Γ(A, U))
    (W : (Over U)ᵒᵖ) (b : Γ(B, W.unop.left)) :
    (actualBilinearSectionLeft X A B D μ hμ U a).val.app W b =
      μ W.unop.left (A.presheaf.map W.unop.hom.op a) b := rfl

/-- Evaluation of the curried map at a genuine section is original
precomposition with the map defined by that section. -/
theorem actualBilinearSectionCurry_evaluation (U : X.Opens) (t : HomSection X D M U) (a : Γ(A, U)) :
    evaluation X A (homSheaf X B M) U
      ((actualBilinearSectionCurry X A B D M μ hμ).app U t) a =
        actualBilinearSectionLeft X A B D μ hμ U a ≫ t := by
  change curryValue X A B D M μ hμ le_rfl t a = _
  ext V b
  rfl

end WP.Geometry.ModuleHomSheaf
