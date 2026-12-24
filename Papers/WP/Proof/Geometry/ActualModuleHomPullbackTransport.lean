import Papers.WP.Proof.Geometry.ActualModuleHomPullbackComposition

/-! Compatibility of actual module-Hom inverse image with normalized
isomorphisms of its two arguments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.Geometry.ModuleHomSheaf.Pullback

open Scheme.Modules

variable {X : Scheme.{0}}

@[reassoc]
theorem homIso_comp_hom {A₀ A₁ A₂ B₀ B₁ B₂ : X.Modules} (a₁ : A₀ ≅ A₁) (b₁ : B₀ ≅ B₁)
    (a₂ : A₁ ≅ A₂) (b₂ : B₁ ≅ B₂) :
    (homIso X a₁ b₁).hom ≫ (homIso X a₂ b₂).hom =
      (homIso X (a₁ ≪≫ a₂) (b₁ ≪≫ b₂)).hom := by
  ext U φ
  let F := SheafOfModules.overFunctor X.ringCatSheaf U
  change F.map a₂.inv ≫ (F.map a₁.inv ≫ φ ≫ F.map b₁.hom) ≫ F.map b₂.hom =
    F.map (a₂.inv ≫ a₁.inv) ≫ φ ≫ F.map (b₁.hom ≫ b₂.hom)
  simp only [Functor.map_comp, Category.assoc]

variable {Y Z : Scheme.{0}}

/-- The canonical module-Hom map with the two target modules identified
by specified actual isomorphisms. -/
def transport (f : X ⟶ Y) {M N : Y.Modules} {M' N' : X.Modules}
    (a : (pullback f).obj M ≅ M') (b : (pullback f).obj N ≅ N') :
    (pullback f).obj (homSheaf Y M N) ⟶ homSheaf X M' N' :=
  comparison f M N ≫ (homIso X a b).hom

set_option maxHeartbeats 520000 in
-- Check the actual comparison by the computed composition and its two naturality maps.
/-- The transported actual Hom comparison composes with both chosen
coefficient identifications. -/
theorem transport_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    {M N : Z.Modules} {M₁ N₁ : Y.Modules} {M₂ N₂ : X.Modules}
    (a₁ : (pullback g).obj M ≅ M₁) (b₁ : (pullback g).obj N ≅ N₁)
    (a₂ : (pullback f).obj M₁ ≅ M₂) (b₂ : (pullback f).obj N₁ ≅ N₂) :
    transport (f ≫ g)
        (((pullbackComp f g).app M).symm ≪≫ (pullback f).mapIso a₁ ≪≫ a₂)
        (((pullbackComp f g).app N).symm ≪≫ (pullback f).mapIso b₁ ≪≫ b₂) =
      (pullbackComp f g).inv.app (homSheaf Z M N) ≫
        (pullback f).map (transport g a₁ b₁) ≫ transport f a₂ b₂ := by
  have h := comparison_naturality f ((pullback g).obj M) ((pullback g).obj N) a₁.inv b₁.hom
  change (pullback f).map (homIso Y a₁ b₁).hom ≫ comparison f M₁ N₁ =
    comparison f ((pullback g).obj M) ((pullback g).obj N) ≫
      (homIso X ((pullback f).mapIso a₁) ((pullback f).mapIso b₁)).hom at h
  simp only [transport, comparison_horizontal f g M N, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h]
  simp only [homIso_comp_hom, Iso.self_symm_id_assoc]

/-- The transported comparison respects equality of the underlying
original scheme morphism, including the inverse-image transport. -/
theorem transport_congr {f f' : X ⟶ Y} (e : f = f') {M N : Y.Modules} {M' N' : X.Modules}
    (a : (pullback f').obj M ≅ M') (b : (pullback f').obj N ≅ N') :
    (pullbackCongr e).hom.app (homSheaf Y M N) ≫ transport f' a b =
      transport f ((pullbackCongr e).app M ≪≫ a) ((pullbackCongr e).app N ≪≫ b) := by
  subst f'
  change (𝟙 _) ≫ transport f a b = transport f (Iso.refl _ ≪≫ a) (Iso.refl _ ≪≫ b)
  rw [Category.id_comp, Iso.refl_trans, Iso.refl_trans]

section TwoPaths

variable {Z Y Y₀ X : Scheme.{0}} (f₁ : Y ⟶ Z) (f₂ : X ⟶ Y)
  (g₁ : Y₀ ⟶ Z) (g₂ : X ⟶ Y₀) (h : g₂ ≫ g₁ = f₂ ≫ f₁)

/-- The stock inverse-image transport between two presentations of
the same composite scheme map. -/
def inverseImagePathIso :
    pullback g₁ ⋙ pullback g₂ ≅ pullback f₁ ⋙ pullback f₂ :=
  pullbackComp g₂ g₁ ≪≫ pullbackCongr h ≪≫ (pullbackComp f₂ f₁).symm

private theorem pathNormalize {C : Type*} [Category* C] {A B D E L : C}
    (a : A ≅ B) (b : B ≅ D) (c : E ≅ D) (u : E ≅ L) (v : A ≅ L)
    (h : (a ≪≫ b ≪≫ c.symm) ≪≫ u = v) :
    b ≪≫ c.symm ≪≫ u = a.symm ≪≫ v := by
  have hh := congrArg (a.symm ≪≫ ·) h
  simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc] using hh

set_option maxHeartbeats 650000 in
-- Compare each pair of argument identifications before forming the actual Hom maps.
/-- The two normalized Hom transports agree when both their source
and target argument isomorphisms agree along the same composite. -/
theorem transport_pasting
    {M N : Z.Modules} {M₁ N₁ : Y.Modules} {M₀ N₀ : Y₀.Modules} {M₂ N₂ : X.Modules}
    (a₁ : (pullback f₁).obj M ≅ M₁) (b₁ : (pullback f₁).obj N ≅ N₁)
    (a₂ : (pullback f₂).obj M₁ ≅ M₂) (b₂ : (pullback f₂).obj N₁ ≅ N₂)
    (a₀ : (pullback g₁).obj M ≅ M₀) (b₀ : (pullback g₁).obj N ≅ N₀)
    (a : (pullback g₂).obj M₀ ≅ M₂) (b : (pullback g₂).obj N₀ ≅ N₂)
    (ha : (inverseImagePathIso f₁ f₂ g₁ g₂ h).app M ≪≫
      (pullback f₂).mapIso a₁ ≪≫ a₂ = (pullback g₂).mapIso a₀ ≪≫ a)
    (hb : (inverseImagePathIso f₁ f₂ g₁ g₂ h).app N ≪≫
      (pullback f₂).mapIso b₁ ≪≫ b₂ = (pullback g₂).mapIso b₀ ≪≫ b) :
    (inverseImagePathIso f₁ f₂ g₁ g₂ h).hom.app (homSheaf Z M N) ≫
      (pullback f₂).map (transport f₁ a₁ b₁) ≫ transport f₂ a₂ b₂ =
    (pullback g₂).map (transport g₁ a₀ b₀) ≫ transport g₂ a b := by
  let P₁ := pullbackComp f₂ f₁
  let P₀ := pullbackComp g₂ g₁
  let E := pullbackCongr h
  let H := homSheaf Z M N
  let aSeq := (P₁.app M).symm ≪≫ (pullback f₂).mapIso a₁ ≪≫ a₂
  let bSeq := (P₁.app N).symm ≪≫ (pullback f₂).mapIso b₁ ≪≫ b₂
  let aDir := (P₀.app M).symm ≪≫ (pullback g₂).mapIso a₀ ≪≫ a
  let bDir := (P₀.app N).symm ≪≫ (pullback g₂).mapIso b₀ ≪≫ b
  have ha' : E.app M ≪≫ aSeq = aDir :=
    pathNormalize (P₀.app M) (E.app M) (P₁.app M) _ _ ha
  have hb' : E.app N ≪≫ bSeq = bDir :=
    pathNormalize (P₀.app N) (E.app N) (P₁.app N) _ _ hb
  have hC : E.hom.app H ≫ transport (f₂ ≫ f₁) aSeq bSeq =
      transport (g₂ ≫ g₁) aDir bDir :=
    (transport_congr h aSeq bSeq).trans (congrArg₂ (transport (g₂ ≫ g₁)) ha' hb')
  have h₁ := transport_comp f₂ f₁ a₁ b₁ a₂ b₂
  have h₀ := transport_comp g₂ g₁ a₀ b₀ a b
  change (P₀.hom.app H ≫ E.hom.app H ≫ P₁.inv.app H) ≫
      (pullback f₂).map (transport f₁ a₁ b₁) ≫ transport f₂ a₂ b₂ = _
  simp only [Category.assoc]
  rw [← h₁, hC, h₀, Iso.hom_inv_id_app_assoc]

end TwoPaths

end WP.Geometry.ModuleHomSheaf.Pullback
