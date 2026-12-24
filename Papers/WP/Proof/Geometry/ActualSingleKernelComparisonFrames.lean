import Papers.WP.Proof.Geometry.ActualGlobalConormalLineAtlas

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

variable {B C B' C' : Scheme.{0}} (σ : B ⟶ C) (τ : B' ⟶ C')
  (f : C' ⟶ C) (g : B' ⟶ B) (h : τ ≫ f = g ≫ σ)

/-- Uniqueness refers to the original canonical ideal map, with its literal inclusion. -/
theorem beta_unique (a : (Scheme.Modules.pullback f).obj (ideal σ) ⟶ ideal τ)
    (ha : a ≫ inclusion τ = (Scheme.Modules.pullback f).map (inclusion σ) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso f).hom) : a = beta σ τ f g h := by
  apply (cancel_mono (inclusion τ)).mp
  rw [ha, beta_inclusion]



/-- This is the actual unit comparison for restriction, obtained through the actual adjunction. -/
theorem restrictUnit_pullbackUnit {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.app (SheafOfModules.unit Y.ringCatSheaf) ≫
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom =
        (Scheme.Modules.restrictUnitIso f).hom := by
  have hr : (Scheme.Modules.restrictAdjunction f).homEquiv _ _
      (Scheme.Modules.restrictUnitIso f).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    rw [Adjunction.homEquiv_unit]
    ext U a
    change ((Y.presheaf.map (homOfLE (f.image_preimage_le U)).op) ≫
      (f.appIso (f ⁻¹ᵁ U)).hom) a = f.app U a
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE_eq_app]
  apply ((Scheme.Modules.restrictAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  change (Scheme.Modules.restrictAdjunction f).homEquiv _ _
      (((Scheme.Modules.restrictAdjunction f).leftAdjointUniq
        (Scheme.Modules.pullbackPushforwardAdjunction f)).hom.app _) ≫ _ = _
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app _ ≫
    (Scheme.Modules.pushforward f).map
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) = _
  have he : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app _ ≫
      (Scheme.Modules.pushforward f).map
        (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit _ _ _).symm
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  rw [he, hu, hr]


/-- On a true open chart the original beta has the actual restricted ideal inclusion. -/
@[reassoc] theorem openBeta_inclusion [IsOpenImmersion f] :
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.app (ideal σ) ≫
      beta σ τ f g h ≫ inclusion τ = chartInclusion σ f := by
  rw [beta_inclusion]
  rw [← NatTrans.naturality_assoc]
  rw [show (WP.Geometry.GlobalConormal.unitPullbackIso f).hom =
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom from rfl]
  rw [restrictUnit_pullbackUnit]
  rfl

theorem inclusion_injective (U : C.Opens) : Function.Injective ((inclusion σ).app U) :=
  (ModuleCat.mono_iff_injective ((sections U).map (inclusion σ))).mp inferInstance

variable [IsOpenImmersion f] [IsClosedImmersion σ] [IsClosedImmersion τ]
  (hp : IsPullback τ g f σ)

include hp in
theorem openBeta_affine_bijective (U : C'.affineOpens) :
    Function.Bijective
      (((Scheme.Modules.restrictFunctorIsoPullback f).hom.app (ideal σ) ≫
        beta σ τ f g h).app U.1) := by
  have he : σ.ker.comap f = τ.ker :=
    WP.Geometry.OriginalMarkedCartier.kernel_comap_of_isPullback σ f τ g hp
  have ha := openBeta_inclusion σ τ f g h
  constructor
  · intro a b hab
    apply chartInclusion_injective σ f U.1
    have e := congrArg ((inclusion τ).app U.1) hab
    change ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app (ideal σ) ≫
      beta σ τ f g h ≫ inclusion τ).app U.1 a =
        ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app (ideal σ) ≫
          beta σ τ f g h ≫ inclusion τ).app U.1 b at e
    rwa [ha] at e
  · intro b
    have hb : (inclusion τ).app U.1 b ∈ τ.ker.ideal U := by
      have hb' : (inclusion τ).app U.1 b ∈ Set.range ((inclusion τ).app U.1) := ⟨b, rfl⟩
      rwa [inclusion_range τ U] at hb'
    have hr : (inclusion τ).app U.1 b ∈ Set.range ((chartInclusion σ f).app U.1) := by
      rw [chartInclusion_range σ f U, he]
      exact hb
    obtain ⟨a, ha'⟩ := hr
    refine ⟨a, inclusion_injective τ U.1 ?_⟩
    change ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app (ideal σ) ≫
      beta σ τ f g h ≫ inclusion τ).app U.1 a = (inclusion τ).app U.1 b
    rw [ha]
    exact ha'

include hp in
/-- True open Cartesian base change of a SINGLE evaluation kernel is canonical, and invertible. -/
theorem openBeta_isIso : IsIso (beta σ τ f g h) := by
  let a := (Scheme.Modules.restrictFunctorIsoPullback f).hom.app (ideal σ) ≫ beta σ τ f g h
  have hi : IsIso ((SheafOfModules.toSheaf C'.ringCatSheaf).map a) := by
    have hb : Opens.IsBasis (Set.range (fun U : C'.affineOpens => U.1)) := by
      convert C'.isBasis_affineOpens using 1
      ext U
      simp
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (openBeta_affine_bijective σ τ f g h hp U)
  have ht : IsIso ((Scheme.Modules.toPresheaf C').map a) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map
      ((SheafOfModules.toSheaf C'.ringCatSheaf).map a))
    infer_instance
  have : IsIso a := isIso_of_reflects_iso _ (Scheme.Modules.toPresheaf C')
  exact IsIso.of_isIso_comp_left
    ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app (ideal σ)) _

include hp in
theorem openConormalMap_isIso : IsIso (conormalMap σ τ f g h) := by
  have := openBeta_isIso σ τ f g h hp
  unfold conormalMap
  infer_instance

end WP.Geometry.SectionConormal.BaseChange

namespace WP.Geometry.GlobalConormal.CanonicalCharts
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.GlobalConormal WP.Geometry.GlobalFourMarked
variable (K : Type) [Field K]

instance evalSection_closed (i : Fin 3) (j : Fin 4) :
    IsClosedImmersion (evalSection K i j) :=
  IsClosedImmersion.spec_of_surjective _ (Polynomial.eval_surjective _)

def localIdealComparison (i : Fin 3) (j : Fin 4) :=
  beta (sectionMap K j) (evalSection K i j) (markedChart K i j) (localBase K i)
    (markedChart_section K i j)

theorem localIdealComparison_isIso (i : Fin 3) (j : Fin 4) :
    IsIso (localIdealComparison K i j) := by
  apply SectionConormal.BaseChange.openBeta_isIso
  exact markedChart_isPullback K i j

def localConormalComparison (i : Fin 3) (j : Fin 4) :=
  conormalMap (sectionMap K j) (evalSection K i j) (markedChart K i j) (localBase K i)
    (markedChart_section K i j)

theorem localConormalComparison_isIso (i : Fin 3) (j : Fin 4) :
    IsIso (localConormalComparison K i j) := by
  apply SectionConormal.BaseChange.openConormalMap_isIso
  exact markedChart_isPullback K i j

end WP.Geometry.GlobalConormal.CanonicalCharts


namespace WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

section Mate
variable {A D : Type*} [Category* A] [Category* D]
  {L₁ L₂ : A ⥤ D} {R₁ R₂ : D ⥤ A}

theorem conjugateWholeHom (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    (M : A) (N : D) (t : L₁.obj M ⟶ N) :
    a₂.homEquiv M N (α.app M ≫ t) =
      a₁.homEquiv M N t ≫ (conjugateEquiv a₁ a₂ α).app N := by
  simp only [Adjunction.homEquiv_unit]
  rw [Functor.map_comp, ← Category.assoc, ← unit_conjugateEquiv,
    Category.assoc, ← (conjugateEquiv a₁ a₂ α).naturality, ← Category.assoc]
end Mate

variable {X Y Z : Scheme.{0}}
/-- Canonical unit pullbacks commute with the STOCK entire-functor composition comparison. -/
theorem pullbackUnit_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).inv.app (SheafOfModules.unit Z.ringCatSheaf) ≫
      (Scheme.Modules.pullback f).map
        (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom =
        SheafOfModules.pullbackObjUnitToUnit (f ≫ g).toRingCatSheafHom := by
  have hc : conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f))
      (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
      (Scheme.Modules.pullbackComp f g).inv = (Scheme.Modules.pushforwardComp f g).hom :=
    SheafOfModules.conjugateEquiv_pullbackComp_inv _ _
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  rw [conjugateWholeHom, hc]
  simp only [Adjunction.comp_homEquiv]
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullback f).map
          (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
          SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app _ = _
  have hf : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
      ((Scheme.Modules.pullback g).obj (SheafOfModules.unit Z.ringCatSheaf))
      (SheafOfModules.unit X.ringCatSheaf)
      ((Scheme.Modules.pullback f).map
        (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
        SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
      SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left _ _
  have hg : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))
      (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom ≫
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforward g).map
          (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_naturality_right _ _
  have uf : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have ug : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have ufg : (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit (f ≫ g).toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  rw [hf, uf, hg, ug, ufg]
  ext U a
  change f.app (g ⁻¹ᵁ U) (g.app U a) = (f ≫ g).app U a
  rw [Scheme.Hom.comp_app]
  rfl



section Compose
variable {B₀ C₀ B₁ C₁ B₂ C₂ : Scheme.{0}}
  (σ₀ : B₀ ⟶ C₀) (σ₁ : B₁ ⟶ C₁) (σ₂ : B₂ ⟶ C₂)
  (f₁ : C₁ ⟶ C₀) (g₁ : B₁ ⟶ B₀) (h₁ : σ₁ ≫ f₁ = g₁ ≫ σ₀)
  (f₂ : C₂ ⟶ C₁) (g₂ : B₂ ⟶ B₁) (h₂ : σ₂ ≫ f₂ = g₂ ≫ σ₁)

include h₁ h₂ in
theorem compositeSquare : σ₂ ≫ (f₂ ≫ f₁) = (g₂ ≫ g₁) ≫ σ₀ := by
  rw [← Category.assoc, h₂, Category.assoc, h₁, Category.assoc]

/-- Composition of the original canonical kernel comparisons, fixed by the inclusion square. -/
theorem beta_comp :
    (Scheme.Modules.pullbackComp f₂ f₁).inv.app (ideal σ₀) ≫
      (Scheme.Modules.pullback f₂).map (beta σ₀ σ₁ f₁ g₁ h₁) ≫ beta σ₁ σ₂ f₂ g₂ h₂ =
    beta σ₀ σ₂ (f₂ ≫ f₁) (g₂ ≫ g₁)
      (compositeSquare σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂) := by
  apply beta_unique
  simp only [Category.assoc]
  rw [beta_inclusion, ← Functor.map_comp_assoc, beta_inclusion, Functor.map_comp]
  simp only [Category.assoc]
  have hn := (Scheme.Modules.pullbackComp f₂ f₁).inv.naturality (inclusion σ₀)
  change (Scheme.Modules.pullback (f₂ ≫ f₁)).map (inclusion σ₀) ≫
    (Scheme.Modules.pullbackComp f₂ f₁).inv.app (unit C₀) =
      (Scheme.Modules.pullbackComp f₂ f₁).inv.app (ideal σ₀) ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullback f₁).map (inclusion σ₀)) at hn
  rw [← reassoc_of% hn]
  change (Scheme.Modules.pullback (f₂ ≫ f₁)).map (inclusion σ₀) ≫
    ((Scheme.Modules.pullbackComp f₂ f₁).inv.app (unit C₀) ≫
      (Scheme.Modules.pullback f₂).map
        (SheafOfModules.pullbackObjUnitToUnit f₁.toRingCatSheafHom) ≫
      SheafOfModules.pullbackObjUnitToUnit f₂.toRingCatSheafHom) = _
  rw [pullbackUnit_comp]
  rfl

end Compose

/-- Isomorphy under iterated pullback depends only on the actual composite scheme map. -/
theorem isIso_iterated_pullback_of_comp_eq {S A D C : Scheme.{0}}
    (v : S ⟶ A) (τ : A ⟶ C) (e : S ⟶ D) (k : D ⟶ C) (h : v ≫ τ = e ≫ k)
    {M N : C.Modules} (a : M ⟶ N) [IsIso ((Scheme.Modules.pullback k).map a)] :
    IsIso ((Scheme.Modules.pullback v).map ((Scheme.Modules.pullback τ).map a)) := by
  have he : IsIso ((Scheme.Modules.pullback e).map ((Scheme.Modules.pullback k).map a)) :=
    inferInstance
  have hc : IsIso ((Scheme.Modules.pullback (e ≫ k)).map a) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp e k) a).mp he
  have hv : IsIso ((Scheme.Modules.pullback (v ≫ τ)).map a) := by
    exact (NatIso.isIso_map_iff (Scheme.Modules.pullbackCongr h) a).mpr hc
  exact (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp v τ) a).mpr hv

end WP.Geometry.SectionConormal.BaseChange
