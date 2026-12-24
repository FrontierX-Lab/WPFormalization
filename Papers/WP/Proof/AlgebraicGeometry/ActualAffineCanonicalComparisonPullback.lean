import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalLineExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTensorPullbackComposition

/-! The canonical comparison of the original affine lines commutes with
scheme inverse image on any further actual affine étale restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1600
set_option maxHeartbeats 1400000

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R A B T U : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing T] [CommRing U]
  [Algebra R A] [Algebra R B] [Algebra R T] [Algebra R U]
  [Algebra A T] [Algebra B T] [Algebra A U] [Algebra B U] [Algebra T U]
  [IsScalarTower R A T] [IsScalarTower R B T] [IsScalarTower R A U] [IsScalarTower R B U]
  [IsScalarTower R T U] [IsScalarTower A T U] [IsScalarTower B T U]
  [Algebra.Etale A T] [Algebra.Etale B T] [Algebra.Etale A U] [Algebra.Etale B U] [Algebra.Etale T U]

private abbrev ct (T : Type) [CommRing T] := CommRingCat.of T

/-- The original affine comparison in the actual scheme inverse image
of each associated line. -/
def affineCanonicalComparison (L : ActualRelativeAffineCanonicalLine R A)
    (M : ActualRelativeAffineCanonicalLine R B)
    (f : ct A ⟶ ct T) (g : ct B ⟶ ct T)
    (hf : f.hom = algebraMap A T) (hg : g.hom = algebraMap B T) :
    (Scheme.Modules.pullback (Spec.map f)).obj L.sheaf ≅ (Scheme.Modules.pullback (Spec.map g)).obj M.sheaf :=
  affineTensorPullback f hf L.coefficientModule ≪≫
    (tilde.functor (ct T)).mapIso (L.extensionCompare (T := T) M).val.toModuleIso ≪≫
    (affineTensorPullback g hg M.coefficientModule).symm

private theorem transport_comparison {C : Type*} [Category C]
    {A A₁ A₂ A₃ A₄ B B₁ B₂ B₃ B₄ : C}
    (i : A ≅ A₁) (j : B ≅ B₁)
    (a : A₁ ≅ A₂) (b : B₁ ≅ B₂)
    (s : A₂ ≅ A₃) (t : B₂ ≅ B₃)
    (c : A₃ ≅ A₄) (d : B₃ ≅ B₄)
    (ea : A ≅ A₄) (eb : B ≅ B₄)
    (h : A₂ ≅ B₂) (h' : A₃ ≅ B₃) (h'' : A₄ ≅ B₄)
    (ha : i ≪≫ a ≪≫ s ≪≫ c = ea) (hb : j ≪≫ b ≪≫ t ≪≫ d = eb)
    (h₀ : h ≪≫ t = s ≪≫ h') (h₁ : c ≪≫ h'' = h' ≪≫ d) :
    i ≪≫ a ≪≫ h ≪≫ b.symm = ea ≪≫ h'' ≪≫ eb.symm ≪≫ j := by
  have h₀' : h = s ≪≫ h' ≪≫ t.symm := by
    calc
      h = (h ≪≫ t) ≪≫ t.symm := by ext1; simp
      _ = _ := by rw [h₀, Iso.trans_assoc]
  have h₁' : h' = c ≪≫ h'' ≪≫ d.symm := by
    calc
      h' = (h' ≪≫ d) ≪≫ d.symm := by ext1; simp
      _ = _ := by rw [← h₁, Iso.trans_assoc]
  rw [← ha, ← hb, h₀', h₁']
  ext1
  simp

/-- Further affine étale restriction of the original comparison agrees
with the comparison for the actual composite affine maps. -/
theorem affineCanonicalComparison_comp (L : ActualRelativeAffineCanonicalLine R A)
    (M : ActualRelativeAffineCanonicalLine R B) (frame : U ≃ₗ[U] U ⊗[B] M.coefficientModule) :
    let f := CommRingCat.ofHom (algebraMap A T)
    let g := CommRingCat.ofHom (algebraMap B T)
    let k := CommRingCat.ofHom (algebraMap T U)
    (affinePullbackCompositeIso f k).app L.sheaf ≪≫
      (Scheme.Modules.pullback (Spec.map k)).mapIso (L.affineCanonicalComparison M f g rfl rfl) =
    L.affineCanonicalComparison M (f ≫ k) (g ≫ k)
        (IsScalarTower.algebraMap_eq A T U).symm (IsScalarTower.algebraMap_eq B T U).symm ≪≫
      (affinePullbackCompositeIso g k).app M.sheaf := by
  let f := CommRingCat.ofHom (algebraMap A T)
  let g := CommRingCat.ofHom (algebraMap B T)
  let k := CommRingCat.ofHom (algebraMap T U)
  let F := Scheme.Modules.pullback (Spec.map k)
  let G := tilde.functor (ct U)
  let i := (affinePullbackCompositeIso f k).app L.sheaf
  let j := (affinePullbackCompositeIso g k).app M.sheaf
  let P := ModuleCat.of T (T ⊗[A] L.coefficientModule)
  let Q := ModuleCat.of T (T ⊗[B] M.coefficientModule)
  let p := affineTensorPullback f rfl L.coefficientModule
  let q := affineTensorPullback g rfl M.coefficientModule
  let s := affineTensorPullback k rfl P
  let t := affineTensorPullback k rfl Q
  let c := (TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U L.coefficientModule).toModuleIso
  let d := (TensorProduct.AlgebraTensorModule.cancelBaseChange B T U U M.coefficientModule).toModuleIso
  let h := (L.extensionCompare (T := T) M).val
  let h' := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl U U) h
  let h'' := (L.extensionCompare (T := U) M).val
  let p' := affineTensorPullback (f ≫ k) (IsScalarTower.algebraMap_eq A T U).symm L.coefficientModule
  let q' := affineTensorPullback (g ≫ k) (IsScalarTower.algebraMap_eq B T U).symm M.coefficientModule
  have ha : i ≪≫ F.mapIso p ≪≫ s ≪≫ G.mapIso c = p' := affineTensorPullback_comp L.coefficientModule
  have hb : j ≪≫ F.mapIso q ≪≫ t ≪≫ G.mapIso d = q' := affineTensorPullback_comp M.coefficientModule
  have h₀ : F.mapIso ((tilde.functor (ct T)).mapIso h.toModuleIso) ≪≫ t =
      s ≪≫ G.mapIso h'.toModuleIso := by
    apply Iso.ext
    exact affineTensorPullback_naturality k rfl h.toModuleIso.hom
  have h₁ : G.mapIso c ≪≫ G.mapIso h''.toModuleIso = G.mapIso h'.toModuleIso ≪≫ G.mapIso d := by
    rw [← G.mapIso_trans, ← G.mapIso_trans]
    congr 1
    apply Iso.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact DFunLike.congr_fun (L.extensionCompare_cancelBaseChange (T := T) M frame) w
  change i ≪≫ F.mapIso (p ≪≫ (tilde.functor (ct T)).mapIso h.toModuleIso ≪≫ q.symm) =
    (p' ≪≫ G.mapIso h''.toModuleIso ≪≫ q'.symm) ≪≫ j
  simp only [F.mapIso_trans, F.mapIso_symm, Iso.trans_assoc]
  exact transport_comparison i j (F.mapIso p) (F.mapIso q) s t
    (G.mapIso c) (G.mapIso d) p' q' _ _ _ ha hb h₀ h₁

/-- The comparison on actual inverse images is the original comparison of
the restricted smooth or nodal affine line presentations. -/
theorem affineCanonicalComparison_eq_restriction (L : ActualRelativeAffineCanonicalLine R A)
    (M : ActualRelativeAffineCanonicalLine R B) :
    L.affineCanonicalComparison M (CommRingCat.ofHom (algebraMap A T)) (CommRingCat.ofHom (algebraMap B T)) rfl rfl =
    L.affineRestrictionSheafIso (T := T) ≪≫
      (tilde.functor (ct T)).mapIso ((L.affineRestriction (T := T)).compare (M.affineRestriction (T := T))).val.toModuleIso ≪≫
      (M.affineRestrictionSheafIso (T := T)).symm := by
  let f := CommRingCat.ofHom (algebraMap A T)
  let g := CommRingCat.ofHom (algebraMap B T)
  let e := (L.affineRestrictionIso (T := T)).val.toModuleIso
  let e' := (M.affineRestrictionIso (T := T)).val.toModuleIso
  let k := ((L.affineRestriction (T := T)).compare (M.affineRestriction (T := T))).val.toModuleIso
  let F := tilde.functor (ct T)
  let p := affineTensorPullback f rfl L.coefficientModule
  let q := affineTensorPullback g rfl M.coefficientModule
  have hL : L.affineRestrictionSheafIso (T := T) = p ≪≫ F.mapIso e := by
    dsimp only [p, affineRestrictionSheafIso, affineTensorPullback]
    rw [Functor.mapIso_trans, Iso.trans_assoc]
    rfl
  have hM : M.affineRestrictionSheafIso (T := T) = q ≪≫ F.mapIso e' := by
    dsimp only [q, affineRestrictionSheafIso, affineTensorPullback]
    rw [Functor.mapIso_trans, Iso.trans_assoc]
    rfl
  have hk : (L.extensionCompare (T := T) M).val.toModuleIso = e ≪≫ k ≪≫ e'.symm := by
    apply Iso.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    rfl
  change p ≪≫ F.mapIso ((L.extensionCompare (T := T) M).val.toModuleIso) ≪≫ q.symm =
    L.affineRestrictionSheafIso (T := T) ≪≫ F.mapIso k ≪≫ (M.affineRestrictionSheafIso (T := T)).symm
  rw [hk, hL, hM, F.mapIso_trans, F.mapIso_trans, F.mapIso_symm]
  apply Iso.ext
  simp

/-- Transport of equal affine maps preserves the same inverse-image
comparison of the original lines. -/
theorem affineCanonicalComparison_congr (L : ActualRelativeAffineCanonicalLine R A)
    (M : ActualRelativeAffineCanonicalLine R B)
    {f f' : ct A ⟶ ct T} {g g' : ct B ⟶ ct T}
    (hf : f.hom = algebraMap A T) (hg : g.hom = algebraMap B T)
    (hf' : f'.hom = algebraMap A T) (hg' : g'.hom = algebraMap B T)
    (ef : f = f') (eg : g = g') :
    (Scheme.Modules.pullbackCongr (congrArg Spec.map ef)).app L.sheaf ≪≫
      L.affineCanonicalComparison M f' g' hf' hg' ≪≫
      ((Scheme.Modules.pullbackCongr (congrArg Spec.map eg)).app M.sheaf).symm =
    L.affineCanonicalComparison M f g hf hg := by
  subst f'
  subst g'
  apply Iso.ext
  simp [Scheme.Modules.pullbackCongr]

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
