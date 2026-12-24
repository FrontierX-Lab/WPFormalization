import Papers.WP.Proof.AlgebraicGeometry.ActualGroundGlobalSectionsFaithfullyFlatSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundGlobalSectionsPullbackSquare

/-! Faithfully flat descent of genuine global-section lifting for an arbitrary affine
scalar arrow. The compatibility square is built from the original pullback maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ModuleHomSheaf.Pullback
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Comparison

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  {X Y : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of A)}
  {u : Y ⟶ X} (hu : u ≫ q = p ≫ Spec.algebraMap R A)
  (M : X.Modules) (N : Y.Modules) (a : (Scheme.Modules.pullback u).obj M ≅ N)

/-- Replacing the pulled module by an isomorphic one preserves actual lifting. -/
theorem actualGroundPullbackTopSections_surjective_compIso
    (hs : Function.Surjective (actualGroundPullbackSection q p u hu M
      ((Scheme.Modules.pullback u).obj M) (𝟙 _) ⊤)) :
    Function.Surjective (actualGroundPullbackSection q p u hu M N a.hom ⊤) := by
  let P := (Scheme.Modules.pullback u).obj M
  let L := Scheme.Modules.pullbackPushforwardAdjunction u
  have h : L.homEquiv M N a.hom =
      L.homEquiv M P (𝟙 _) ≫ (Scheme.Modules.pushforward u).map a.hom := by
    rw [← L.homEquiv_naturality_right, Category.id_comp]
  intro s
  obtain ⟨x, hx⟩ := hs (a.inv.app ⊤ s)
  refine ⟨x, ?_⟩
  change (L.homEquiv M N a.hom).app ⊤ x = s
  change (L.homEquiv M P (𝟙 _)).app ⊤ x = a.inv.app ⊤ s at hx
  rw [h, schemeHom_comp_apply, Scheme.Modules.pushforward_map_app, hx]
  exact congrArg (fun z : N ⟶ N => z.app ⊤ s) a.inv_hom_id

end Comparison

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
  {X Y X' Y' : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of A)}
  {q' : X' ⟶ Spec (CommRingCat.of T)} {p' : Y' ⟶ Spec (CommRingCat.of (A ⊗[R] T))}
  {u : Y ⟶ X} {v : X' ⟶ X} {w : Y' ⟶ Y} {u' : Y' ⟶ X'}
  (hu : u ≫ q = p ≫ Spec.algebraMap R A)
  (hu' : u' ≫ q' = p' ≫ Spec.algebraMap T (A ⊗[R] T))
  (Hv : IsPullback v q' q (Spec.algebraMap R T))
  (Hw : IsPullback w p' p (Spec.algebraMap A (A ⊗[R] T)))
  (h : u' ≫ v = w ≫ u)
  (M : X.Modules) (N : Y.Modules) (α : (Scheme.Modules.pullback u).obj M ≅ N)

include Hv Hw h in
/-- Surjectivity on the actual changed family, with its unchanged pullback module,
implies surjectivity onto the specified original module. The comparison of the
two iterated pullbacks is derived from the given equality of scheme morphisms. -/
theorem actualGroundPullbackTopSections_surjective_of_faithfullyFlat_lift
    [Module.FaithfullyFlat R T] [M.IsQuasicoherent] [N.IsQuasicoherent]
    [QuasiCompact q] [IsSeparated q] [QuasiCompact p] [IsSeparated p]
    (hs : Function.Surjective (actualGroundPullbackSection q' p' u' hu'
      ((Scheme.Modules.pullback v).obj M)
      ((Scheme.Modules.pullback u').obj ((Scheme.Modules.pullback v).obj M)) (𝟙 _) ⊤)) :
    Function.Surjective (actualGroundPullbackSection q p u hu M N α.hom ⊤) := by
  let M' := (Scheme.Modules.pullback v).obj M
  let N' := (Scheme.Modules.pullback w).obj N
  let β : (Scheme.Modules.pullback u').obj M' ≅ N' :=
    (Scheme.Modules.pullbackComp u' v).app M ≪≫
      (Scheme.Modules.pullbackCongr h).app M ≪≫
        ((Scheme.Modules.pullbackComp w u).app M).symm ≪≫ (Scheme.Modules.pullback w).mapIso α
  have ht := actualGroundPullbackTopSections_surjective_compIso hu' M' N' β hs
  refine actualGroundPullbackTopSections_surjective_of_faithfullyFlat_square hu hu' Hv Hw
    M N M' N' α.hom β.hom (𝟙 _) (𝟙 _) ?_ ht
  refine actualGroundPullbackTopSections_square hu hu' Hv.w Hw.w h
    M N M' N' α.hom β.hom (𝟙 _) (𝟙 _) ?_
  change (Scheme.Modules.pullbackComp u' v).inv.app M ≫
      (Scheme.Modules.pullback u').map (𝟙 M') ≫ β.hom =
    (Scheme.Modules.pullbackCongr h).hom.app M ≫ (Scheme.Modules.pullbackComp w u).inv.app M ≫
      (Scheme.Modules.pullback w).map α.hom ≫ 𝟙 N'
  have hi : (Scheme.Modules.pullback u').map (𝟙 M') ≫ β.hom = β.hom :=
    (congrArg (· ≫ β.hom) ((Scheme.Modules.pullback u').map_id M')).trans (Category.id_comp _)
  rw [hi, Category.comp_id ((Scheme.Modules.pullback w).map α.hom)]
  exact ((Scheme.Modules.pullbackComp u' v).app M).inv_hom_id_assoc _

/-- The other vertical pullback and its commutation are forced by the three original
Cartesian squares over the tensor-product square of affine bases. -/
theorem actualGroundPullbackTopSections_surjective_of_faithfullyFlat_tower
    [Module.FaithfullyFlat R T] [M.IsQuasicoherent] [N.IsQuasicoherent]
    [QuasiCompact q] [IsSeparated q]
    (H₀ : IsPullback u p q (Spec.algebraMap R A))
    (H₁ : IsPullback v q' q (Spec.algebraMap R T))
    (H₂ : IsPullback u' p' q' (Spec.algebraMap T (A ⊗[R] T)))
    (hs : Function.Surjective (actualGroundPullbackSection q' p' u' H₂.w
      ((Scheme.Modules.pullback v).obj M)
      ((Scheme.Modules.pullback u').obj ((Scheme.Modules.pullback v).obj M)) (𝟙 _) ⊤)) :
    Function.Surjective (actualGroundPullbackSection q p u H₀.w M N α.hom ⊤) := by
  let a := Spec.algebraMap R A
  let b := Spec.algebraMap R T
  let c := Spec.algebraMap A (A ⊗[R] T)
  let d := Spec.algebraMap T (A ⊗[R] T)
  have hsquare : IsPullback c d a b :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A T)
  have HP : IsPullback (u' ≫ v) p' q (c ≫ a) := by
    rw [hsquare.w]
    exact H₂.paste_horiz H₁
  have hw : (u' ≫ v) ≫ q = (p' ≫ c) ≫ a := by rw [HP.w, Category.assoc]
  let r := H₀.lift (u' ≫ v) (p' ≫ c) hw
  have Hr : IsPullback r p' p c := HP.of_right' H₀
  have hr : u' ≫ v = r ≫ u := (H₀.lift_fst _ _ hw).symm
  let : QuasiCompact p := MorphismProperty.of_isPullback (P := @QuasiCompact) H₀ inferInstance
  let : IsSeparated p := MorphismProperty.of_isPullback (P := @IsSeparated) H₀ inferInstance
  exact actualGroundPullbackTopSections_surjective_of_faithfullyFlat_lift
    H₀.w H₂.w H₁ Hr hr M N α hs

end WP.AlgebraicGeometry.MarkedCurves
