import Papers.WP.Proof.Geometry.ModuleHomSheafPullback

/-! Horizontal composition of the actual open charts used by module-Hom
inverse image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.Geometry.ModuleHomSheaf.Pullback

open Scheme.Modules

variable {X Y Z X' Y' Z' : Scheme.{0}}
  (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
  (i : X' ⟶ X) (j : Y' ⟶ Y) (k : Z' ⟶ Z)
  (hf : f' ≫ j = i ≫ f) (hg : g' ≫ k = j ≫ g)

include hf hg in
private theorem horizontal_comm :
    (f' ≫ g') ≫ k = i ≫ (f ≫ g) := by
  rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

private theorem squarePushforwardIso_horizontal :
    pasteRightSquareIso (squarePushforwardIso g g' j k hg).symm
      (squarePushforwardIso f f' i j hf).symm (pushforwardComp f g)
      (pushforwardComp f' g') =
    (squarePushforwardIso (f ≫ g) (f' ≫ g') i k (horizontal_comm f g f' g' i j k hf hg)).symm :=
  by
    ext M U x
    simp only [pasteRightSquareIso, squarePushforwardIso, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Scheme.Modules.Hom.comp_app,
      pushforwardComp_hom_app_app, pushforwardComp_inv_app_app, pushforward_map_app,
      pushforwardCongr_inv_app_app, ConcreteCategory.comp_apply,
      Category.comp_id, Category.id_comp]
    change M.presheaf.map _ (M.presheaf.map _ x) = M.presheaf.map _ x
    rw [← M.presheaf.map_comp_apply]
    rfl

variable [IsOpenImmersion i] [IsOpenImmersion j] [IsOpenImmersion k]

private theorem squareRestrictionIso_hom_mate :
    conjugateEquiv ((restrictAdjunction j).comp (pullbackPushforwardAdjunction f'))
      ((pullbackPushforwardAdjunction f).comp (restrictAdjunction i))
      (squareRestrictionIso f f' i j hf).hom =
      (squarePushforwardIso f f' i j hf).inv := by
  apply conjugate_inverse _ _ (squareRestrictionIso f f' i j hf).symm
    (squarePushforwardIso f f' i j hf)
  rw [Iso.symm_hom, squareRestrictionIso_inv_mate, Equiv.apply_symm_apply]

set_option maxHeartbeats 650000 in
-- The two horizontal comparisons are identified by their actual pushforward mates.
/-- Restricting the inverse image along the composite scheme map is
the horizontally pasted pair of actual open-chart comparisons. -/
theorem squareRestrictionIso_horizontal :
    pasteSquareIso (squareRestrictionIso g g' j k hg).symm
      (squareRestrictionIso f f' i j hf).symm
      (pullbackComp f g).symm (pullbackComp f' g').symm =
    (squareRestrictionIso (f ≫ g) (f' ≫ g') i k (horizontal_comm f g f' g' i j k hf hg)).symm :=
  by
    apply Iso.ext_inv
    apply (conjugateEquiv
      ((restrictAdjunction k).comp (pullbackPushforwardAdjunction (f' ≫ g')))
      ((pullbackPushforwardAdjunction (f ≫ g)).comp (restrictAdjunction i))).injective
    rw [pasteSquareIso_mate (restrictAdjunction k) (restrictAdjunction j)
      (restrictAdjunction i) (pullbackPushforwardAdjunction g) (pullbackPushforwardAdjunction f)
      (pullbackPushforwardAdjunction (f ≫ g)) (pullbackPushforwardAdjunction g')
      (pullbackPushforwardAdjunction f') (pullbackPushforwardAdjunction (f' ≫ g'))
      _ _ _ _ (pushforwardComp f g) (pushforwardComp f' g')
      (squarePushforwardIso g g' j k hg).symm (squarePushforwardIso f f' i j hf).symm]
    · rw [Iso.symm_inv, squareRestrictionIso_hom_mate]
      exact congrArg Iso.hom (squarePushforwardIso_horizontal f g f' g' i j k hf hg)
    · exact conjugateEquiv_pullbackComp_inv f g
    · exact conjugateEquiv_pullbackComp_inv f' g'
    · exact squareRestrictionIso_hom_mate g g' j k hg
    · exact squareRestrictionIso_hom_mate f f' i j hf

set_option maxHeartbeats 650000 in
-- The component naturality of the true pullback composition normalizes the middle local arrow.
/-- The local O-linear arrow pulled back along a horizontal pair of
actual squares is the arrow pulled back along their composite square. -/
theorem squarePullMap_horizontal (M N : Z.Modules) (φ : M.restrict k ⟶ N.restrict k) :
    squarePullMap (f ≫ g) (f' ≫ g') i k (horizontal_comm f g f' g' i j k hf hg) M N φ =
    (restrictFunctor i).map ((pullbackComp f g).inv.app M) ≫
      squarePullMap f f' i j hf ((pullback g).obj M) ((pullback g).obj N)
        (squarePullMap g g' j k hg M N φ) ≫
      (restrictFunctor i).map ((pullbackComp f g).hom.app N) := by
  have hp : (pasteSquareIso (squareRestrictionIso g g' j k hg).symm
      (squareRestrictionIso f f' i j hf).symm
      (pullbackComp f g).symm (pullbackComp f' g').symm).symm =
      squareRestrictionIso (f ≫ g) (f' ≫ g') i k (horizontal_comm f g f' g' i j k hf hg) :=
    congrArg Iso.symm (squareRestrictionIso_horizontal f g f' g' i j k hf hg)
  unfold squarePullMap
  rw [← hp]
  simp only [pasteSquareIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp,
    Category.assoc, Category.id_comp]
  have h := (pullbackComp f' g').hom.naturality φ
  change (pullback f').map ((pullback g').map φ) ≫ (pullbackComp f' g').hom.app (N.restrict k) =
    (pullbackComp f' g').hom.app (M.restrict k) ≫ (pullback (f' ≫ g')).map φ at h
  rw [← reassoc_of% h]
  simp only [Iso.hom_inv_id_app_assoc]

section ActualOpens

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
open WP.Geometry.ThreeChartLineSheaf

private theorem openChartMap_comp (U : Z.Opens) :
    openChartMap f (g ⁻¹ᵁ U) ≫ openChartMap g U = openChartMap (f ≫ g) U := by
  apply (cancel_mono U.ι).mp
  rw [Category.assoc, openChartMap_triangle g U, ← Category.assoc,
    openChartMap_triangle f (g ⁻¹ᵁ U), Category.assoc, openChartMap_triangle (f ≫ g) U]
  rfl

private theorem squarePullMap_chartCongr {A B C D : Scheme.{0}}
    (f : A ⟶ B) (i : C ⟶ A) (j : D ⟶ B) [IsOpenImmersion i] [IsOpenImmersion j]
    {q q' : C ⟶ D} (e : q = q') (h : q ≫ j = i ≫ f) (h' : q' ≫ j = i ≫ f)
    (M N : B.Modules) (φ : M.restrict j ⟶ N.restrict j) :
    squarePullMap f q i j h M N φ = squarePullMap f q' i j h' M N φ := by
  subst q'
  rfl

set_option maxHeartbeats 650000 in
-- The chart map for the composite is the literal map on the actual inverse-image open.
/-- The genuine local O-linear pullback comparison composes along any
two scheme morphisms, with the stock pseudofunctor transport. -/
theorem localPullSchemeMap_horizontal (M N : Z.Modules) (U : Z.Opens)
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) :
    localPullSchemeMap (f ≫ g) M N U φ =
    (restrictFunctor ((f ≫ g) ⁻¹ᵁ U).ι).map ((pullbackComp f g).inv.app M) ≫
      localPullSchemeMap f ((pullback g).obj M) ((pullback g).obj N) (g ⁻¹ᵁ U)
        (localPullSchemeMap g M N U φ) ≫
      (restrictFunctor ((f ≫ g) ⁻¹ᵁ U).ι).map ((pullbackComp f g).hom.app N) := by
  let i := ((f ≫ g) ⁻¹ᵁ U).ι
  let j := (g ⁻¹ᵁ U).ι
  let k := U.ι
  let f' := openChartMap f (g ⁻¹ᵁ U)
  let g' := openChartMap g U
  let hf : f' ≫ j = i ≫ f := openChartMap_triangle f (g ⁻¹ᵁ U)
  let hg : g' ≫ k = j ≫ g := openChartMap_triangle g U
  have h := squarePullMap_horizontal f g f' g' i j k hf hg M N φ
  have he := squarePullMap_chartCongr (f ≫ g) i k (openChartMap_comp f g U)
    (horizontal_comm f g f' g' i j k hf hg) (openChartMap_triangle (f ≫ g) U) M N φ
  exact he.symm.trans h

end ActualOpens

end WP.Geometry.ModuleHomSheaf.Pullback
