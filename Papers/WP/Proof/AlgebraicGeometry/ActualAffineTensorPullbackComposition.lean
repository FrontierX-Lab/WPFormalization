import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCoefficientExtensionComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineAssociatedPullbackComposition

/-! Actual scheme inverse image of the associated module follows the
same tensor cancellation as composable affine coefficient restrictions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1600
set_option maxHeartbeats 550000

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A T U : Type} [CommRing A] [CommRing T] [CommRing U]
  [Algebra A T] [Algebra A U] [Algebra T U] [IsScalarTower A T U]

/-- Affine inverse image of the actual associated module, read directly
in its coefficient tensor module. -/
def affineTensorPullback (f : CommRingCat.of A ⟶ CommRingCat.of T)
    (h : f.hom = algebraMap A T) (M : ModuleCat A) :
    (Scheme.Modules.pullback (Spec.map f)).obj
      (tilde (R := CommRingCat.of A) M) ≅
        tilde (R := CommRingCat.of T) (ModuleCat.of T (T ⊗[A] M)) :=
  (affineAssociatedModuleBaseChangeIso f).app M ≪≫
    (tilde.functor (CommRingCat.of T)).mapIso (affineCoefficientTensorIso f.hom h M)

/-- An affine inverse image carries the same original linear map to
the ordinary tensor extension on the coefficient modules. -/
theorem affineTensorPullback_naturality (f : CommRingCat.of A ⟶ CommRingCat.of T)
    (h : f.hom = algebraMap A T) {M N : ModuleCat A} (e : M ⟶ N) :
    (Scheme.Modules.pullback (Spec.map f)).map ((tilde.functor (CommRingCat.of A)).map e) ≫
      (affineTensorPullback f h N).hom =
    (affineTensorPullback f h M).hom ≫
      (tilde.functor (CommRingCat.of T)).map
        (ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lTensor T T e.hom)) := by
  let B := affineAssociatedModuleBaseChangeIso f
  let G := tilde.functor (CommRingCat.of T)
  let F := Scheme.Modules.pullback (Spec.map f)
  let H := tilde.functor (CommRingCat.of A)
  let eM := (affineCoefficientTensorIso f.hom h M).hom
  let eN := (affineCoefficientTensorIso f.hom h N).hom
  let l := ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lTensor T T e.hom)
  let E := ModuleCat.extendScalars f.hom
  have hN : F.map (H.map e) ≫ B.hom.app N = B.hom.app M ≫ G.map (E.map e) :=
    B.hom.naturality e
  have he : E.map e ≫ eN = eM ≫ l := affineCoefficientTensorIso_naturality f.hom h e
  change F.map (H.map e) ≫ (B.hom.app N ≫ G.map eN) = (B.hom.app M ≫ G.map eM) ≫ G.map l
  calc
    _ = (F.map (H.map e) ≫ B.hom.app N) ≫ G.map eN := (Category.assoc _ _ _).symm
    _ = (B.hom.app M ≫ G.map (E.map e)) ≫ G.map eN := congrArg (· ≫ G.map eN) hN
    _ = B.hom.app M ≫ G.map (E.map e ≫ eN) := by rw [Category.assoc, G.map_comp]
    _ = B.hom.app M ≫ G.map (eM ≫ l) := congrArg (fun d => B.hom.app M ≫ G.map d) he
    _ = _ := by rw [G.map_comp, Category.assoc]

private theorem pasteSquareIso_app {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [Category* C₀] [Category* C₁] [Category* C₂] [Category* D₀] [Category* D₁] [Category* D₂]
    {F₀ : C₀ ⥤ D₀} {F₁ : C₁ ⥤ D₁} {F₂ : C₂ ⥤ D₂}
    {S₀ : C₀ ⥤ C₁} {S₁ : C₁ ⥤ C₂} {S : C₀ ⥤ C₂}
    {T₀ : D₀ ⥤ D₁} {T₁ : D₁ ⥤ D₂} {T : D₀ ⥤ D₂}
    (a : F₀ ⋙ T₀ ≅ S₀ ⋙ F₁) (b : F₁ ⋙ T₁ ≅ S₁ ⋙ F₂)
    (cS : S ≅ S₀ ⋙ S₁) (cT : T ≅ T₀ ⋙ T₁) (M : C₀) :
    (pasteSquareIso a b cS cT).app M =
      (cT.app (F₀.obj M) ≪≫ T₁.mapIso (a.app M) ≪≫ b.app (S₀.obj M)) ≪≫ F₂.mapIso (cS.app M).symm := by
  apply Iso.ext
  simp [pasteSquareIso]

private theorem tensor_comparison_paste {C : Type*} [Category C]
    {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : C}
    (i : X₀ ≅ X₁) (a : X₁ ≅ X₂) (b : X₂ ≅ X₃) (c : X₃ ≅ X₄)
    (d : X₄ ≅ X₅) (e : X₅ ≅ X₆)
    (c' : X₂ ≅ X₇) (b' : X₇ ≅ X₄)
    (p : X₀ ≅ X₈) (r : X₈ ≅ X₇) (q : X₈ ≅ X₆)
    (hn : b ≪≫ c = c' ≪≫ b')
    (hi : i ≪≫ a ≪≫ c' = p ≪≫ r)
    (ht : r ≪≫ b' ≪≫ d ≪≫ e = q) :
    i ≪≫ (a ≪≫ b) ≪≫ c ≪≫ d ≪≫ e = p ≪≫ q := by
  calc
    _ = i ≪≫ a ≪≫ (b ≪≫ c) ≪≫ d ≪≫ e := by simp only [Iso.trans_assoc]
    _ = (i ≪≫ a ≪≫ c') ≪≫ b' ≪≫ d ≪≫ e := by rw [hn]; simp only [Iso.trans_assoc]
    _ = _ := by rw [hi, Iso.trans_assoc, ht]

/-- Two successive affine inverse images give the direct literal inverse image,
using the actual tensor cancellation of the coefficient extensions. -/
theorem affineTensorPullback_comp (M : ModuleCat A) :
    let f := CommRingCat.ofHom (algebraMap A T)
    let g := CommRingCat.ofHom (algebraMap T U)
    let F := Scheme.Modules.pullback (Spec.map g)
    let I := (affinePullbackCompositeIso f g).app ((tilde.functor (CommRingCat.of A)).obj M)
    I ≪≫ F.mapIso (affineTensorPullback f rfl M) ≪≫
      affineTensorPullback g rfl (ModuleCat.of T (T ⊗[A] M)) ≪≫
      (tilde.functor (CommRingCat.of U)).mapIso
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U M).toModuleIso =
    affineTensorPullback (f ≫ g) (IsScalarTower.algebraMap_eq A T U).symm M := by
  let f := CommRingCat.ofHom (algebraMap A T)
  let g := CommRingCat.ofHom (algebraMap T U)
  let β := affineAssociatedModuleBaseChangeIso f
  let γ := affineAssociatedModuleBaseChangeIso g
  let δ := affineAssociatedModuleBaseChangeIso (f ≫ g)
  let F := Scheme.Modules.pullback (Spec.map g)
  let G := tilde.functor (CommRingCat.of U)
  let e := affineCoefficientTensorIso f.hom rfl M
  let e' := affineCoefficientTensorIso g.hom rfl (ModuleCat.of T (T ⊗[A] M))
  let s := ModuleCat.extendScalarsComp f.hom g.hom
  let c := (TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U M).toModuleIso
  let d := affineCoefficientTensorIso (f ≫ g).hom (IsScalarTower.algebraMap_eq A T U).symm M
  let I := (affinePullbackCompositeIso f g).app ((tilde.functor (CommRingCat.of A)).obj M)
  have hs : (s.app M) ≪≫ (ModuleCat.extendScalars g.hom).mapIso e ≪≫ e' ≪≫ c = d :=
    affineCoefficientTensorIso_comp (T := T) (U := U) M
  have hβ := congrArg (fun i => i.app M) (affineAssociatedModuleBaseChangeIso_comp f g)
  have hβ' : I ≪≫ F.mapIso (β.app M) ≪≫ γ.app ((ModuleCat.extendScalars f.hom).obj M) =
      δ.app M ≪≫ G.mapIso (s.app M) := by
    have hh : (I ≪≫ F.mapIso (β.app M) ≪≫ γ.app ((ModuleCat.extendScalars f.hom).obj M)) ≪≫
        G.mapIso (s.app M).symm = δ.app M := by
      calc
        _ = (pasteSquareIso β γ s (affinePullbackCompositeIso f g)).app M :=
          (pasteSquareIso_app β γ s (affinePullbackCompositeIso f g) M).symm
        _ = _ := hβ
    apply Iso.ext
    apply (cancel_mono (G.map (s.app M).inv)).mp
    calc
      _ = (δ.app M).hom := congrArg Iso.hom hh
      _ = _ := by
        simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
          ← G.map_comp, Iso.hom_inv_id, G.map_id]
        exact (Category.comp_id _).symm
  have hn : F.mapIso ((tilde.functor (CommRingCat.of T)).mapIso e) ≪≫ γ.app (ModuleCat.of T (T ⊗[A] M)) =
      γ.app ((ModuleCat.extendScalars f.hom).obj M) ≪≫ G.mapIso ((ModuleCat.extendScalars g.hom).mapIso e) := by
    apply Iso.ext
    exact γ.hom.naturality e.hom
  have hs' : G.mapIso (s.app M) ≪≫ G.mapIso ((ModuleCat.extendScalars g.hom).mapIso e) ≪≫
      G.mapIso e' ≪≫ G.mapIso c = G.mapIso d := by
    rw [← G.mapIso_trans, ← G.mapIso_trans, ← G.mapIso_trans]
    exact congrArg G.mapIso hs
  change I ≪≫ F.mapIso (β.app M ≪≫ (tilde.functor (CommRingCat.of T)).mapIso e) ≪≫
      γ.app _ ≪≫ G.mapIso e' ≪≫ G.mapIso c = δ.app M ≪≫ G.mapIso d
  rw [F.mapIso_trans]
  exact tensor_comparison_paste I (F.mapIso (β.app M)) _ _ (G.mapIso e') (G.mapIso c)
    _ _ (δ.app M) (G.mapIso (s.app M)) (G.mapIso d) hn hβ' hs'

end WP.AlgebraicGeometry.MarkedCurves
