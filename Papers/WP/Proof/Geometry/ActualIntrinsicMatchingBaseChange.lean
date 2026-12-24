import Papers.WP.Proof.Geometry.ActualIntrinsicCommonFrameMatching

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange
variable {X Y Z W : Scheme.{0}}

def framePullback (f : X ⟶ Y) {M : Y.Modules} (e : unit Y ≅ M) :
    unit X ≅ (Scheme.Modules.pullback f).obj M :=
  (WP.Geometry.GlobalConormal.unitPullbackIso f).symm ≪≫
    (Scheme.Modules.pullback f).mapIso e

@[reassoc] theorem unitPullback_inv_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (WP.Geometry.GlobalConormal.unitPullbackIso f).inv ≫
      (Scheme.Modules.pullback f).map (WP.Geometry.GlobalConormal.unitPullbackIso g).inv ≫
        (Scheme.Modules.pullbackComp f g).hom.app (unit Z) =
      (WP.Geometry.GlobalConormal.unitPullbackIso (f ≫ g)).inv := by
  apply (cancel_mono (WP.Geometry.GlobalConormal.unitPullbackIso (f ≫ g)).hom).mp
  rw [Iso.inv_hom_id, ← unitPullback_comp f g]
  simp only [Category.assoc (obj := X.Modules), Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id]

theorem framePullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules} (e : unit Z ≅ M) :
    framePullback f (framePullback g e) ≪≫ (Scheme.Modules.pullbackComp f g).app M =
      framePullback (f ≫ g) e := by
  apply Iso.ext
  simp only [framePullback, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc (obj := X.Modules), Iso.app_hom]
  rw [← Functor.comp_map, NatTrans.naturality]
  rw [unitPullback_inv_comp_assoc]

theorem framePullback_post (f : X ⟶ Y) {M N : Y.Modules}
    (e : unit Y ≅ M) (a : M ≅ N) :
    framePullback f (e ≪≫ a) = framePullback f e ≪≫ (Scheme.Modules.pullback f).mapIso a := by
  apply Iso.ext
  simp only [framePullback, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc (obj := X.Modules)]

theorem framePullback_congr {f f' : X ⟶ Y} (h : f = f') {M : Y.Modules} (e : unit Y ≅ M) :
    framePullback f e ≪≫ (Scheme.Modules.pullbackCongr h).app M = framePullback f' e := by
  subst f'
  apply Iso.ext
  simp [Scheme.Modules.pullbackCongr, Iso.app_hom]

theorem pullbackComp_congr_left {f f' : X ⟶ Y} (hf : f = f') (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackCongr hf).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackComp f' g).hom.app M =
    (Scheme.Modules.pullbackComp f g).hom.app M ≫
      (Scheme.Modules.pullbackCongr (congrArg (fun a => a ≫ g) hf)).hom.app M := by
  subst f'
  simp [Scheme.Modules.pullbackCongr]

theorem pullbackComp_congr_right (f : X ⟶ Y) {g g' : Y ⟶ Z} (hg : g = g') (M : Z.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr hg).hom.app M) ≫
      (Scheme.Modules.pullbackComp f g').hom.app M =
    (Scheme.Modules.pullbackComp f g).hom.app M ≫
      (Scheme.Modules.pullbackCongr (congrArg (fun a => f ≫ a) hg)).hom.app M := by
  subst g'
  simp [Scheme.Modules.pullbackCongr]

theorem pullbackComp_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (M : W.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).hom.app M) ≫
      (Scheme.Modules.pullbackComp f (g ≫ h)).hom.app M =
    (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj M) ≫
      (Scheme.Modules.pullbackComp (f ≫ g) h).hom.app M := by
  have ha := congrArg (fun a => a.app M) (Scheme.Modules.pseudofunctor_associativity f g h)
  change (Scheme.Modules.pullbackComp f (g ≫ h)).inv.app M ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).inv.app M) ≫
        (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj M) ≫
          (Scheme.Modules.pullbackComp (f ≫ g) h).hom.app M = 𝟙 _ at ha
  apply (cancel_epi ((Scheme.Modules.pullback f).map
    ((Scheme.Modules.pullbackComp g h).inv.app M))).mp
  apply (cancel_epi ((Scheme.Modules.pullbackComp f (g ≫ h)).inv.app M)).mp
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_app]
  exact ha.symm


def pathFrame (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (h : f ≫ g = p)
    {M : Z.Modules} (e : unit Y ≅ (Scheme.Modules.pullback g).obj M) :
    unit X ≅ (Scheme.Modules.pullback p).obj M :=
  framePullback f e ≪≫ (Scheme.Modules.pullbackComp f g).app M ≪≫
    (Scheme.Modules.pullbackCongr h).app M

theorem framePullback_paste (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    {M : W.Modules} (e : unit Z ≅ (Scheme.Modules.pullback h).obj M) :
    framePullback f (framePullback g e ≪≫ (Scheme.Modules.pullbackComp g h).app M) ≪≫
      (Scheme.Modules.pullbackComp f (g ≫ h)).app M =
    framePullback (f ≫ g) e ≪≫ (Scheme.Modules.pullbackComp (f ≫ g) h).app M := by
  rw [framePullback_post]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Category.assoc (obj := X.Modules)]
  rw [pullbackComp_assoc, ← Category.assoc (obj := X.Modules)]
  change ((framePullback f (framePullback g e) ≪≫
    (Scheme.Modules.pullbackComp f g).app ((Scheme.Modules.pullback h).obj M)) ≪≫
      (Scheme.Modules.pullbackComp (f ≫ g) h).app M).hom = _
  rw [framePullback_comp]
  rfl

theorem pathFrame_congr {f f' : X ⟶ Y} (hf : f = f')
    (g : Y ⟶ Z) (p : X ⟶ Z) (h : f ≫ g = p) (h' : f' ≫ g = p)
    {M : Z.Modules} (e : unit Y ≅ (Scheme.Modules.pullback g).obj M) :
    pathFrame f g p h e = pathFrame f' g p h' e := by
  subst f'
  rfl

theorem pathFrame_paste (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (q : Y ⟶ W) (hq : g ≫ h = q) (p : X ⟶ W) (hp : f ≫ q = p)
    {M : W.Modules} (e : unit Z ≅ (Scheme.Modules.pullback h).obj M) :
    pathFrame f q p hp (pathFrame g h q hq e) =
    pathFrame (f ≫ g) h p ((Category.assoc f g h).trans
      ((congrArg (fun a => f ≫ a) hq).trans hp)) e := by
  subst q
  subst p
  simp only [pathFrame, Scheme.Modules.pullbackCongr, eqToIso_refl]
  apply Iso.ext
  simp only [Iso.trans_hom]
  exact congrArg Iso.hom (framePullback_paste f g h e)


theorem pathFrame_undescend (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (p : X ⟶ Z) (hp : f ≫ g = p) {M : W.Modules}
    (e : unit Y ≅ (Scheme.Modules.pullback (g ≫ h)).obj M) :
    pathFrame f g p hp (e ≪≫ ((Scheme.Modules.pullbackComp g h).app M).symm) ≪≫
      (Scheme.Modules.pullbackComp p h).app M =
    pathFrame f (g ≫ h) (p ≫ h) ((Category.assoc f g h).symm.trans
      (congrArg (fun a => a ≫ h) hp)) e := by
  subst p
  simp only [pathFrame, Scheme.Modules.pullbackCongr, eqToIso_refl]
  rw [framePullback_post]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    Category.assoc (obj := X.Modules)]
  rw [← pullbackComp_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

theorem commonFrame_paste (t : X ⟶ Y) (a : Y ⟶ Z) (b : Z ⟶ W)
    (s : Y ⟶ W) (hs : a ≫ b = s) {A B : Scheme.{0}} (u : X ⟶ A) (v : A ⟶ Z)
    (l : A ⟶ B) (c : X ⟶ B) (σ : B ⟶ W)
    (ht : t ≫ a = u ≫ v) (hv : v ≫ b = l ≫ σ) (hu : u ≫ l = c)
    (hg : t ≫ s = c ≫ σ) {M : W.Modules}
    (e : unit Z ≅ (Scheme.Modules.pullback b).obj M) :
    pathFrame t s (c ≫ σ) hg (pathFrame a b s hs e) ≪≫
      ((Scheme.Modules.pullbackComp c σ).app M).symm =
    pathFrame u l c hu (pathFrame v b (l ≫ σ) hv e ≪≫
      ((Scheme.Modules.pullbackComp l σ).app M).symm) := by
  apply Iso.ext
  apply (cancel_mono ((Scheme.Modules.pullbackComp c σ).app M).hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc (obj := X.Modules), Iso.inv_hom_id_app, Category.comp_id]
  change (pathFrame t s (c ≫ σ) hg (pathFrame a b s hs e)).hom =
    (pathFrame u l c hu (pathFrame v b (l ≫ σ) hv e ≪≫
      ((Scheme.Modules.pullbackComp l σ).app M).symm) ≪≫
      (Scheme.Modules.pullbackComp c σ).app M).hom
  rw [pathFrame_undescend, pathFrame_paste, pathFrame_paste]
  exact congrArg Iso.hom (pathFrame_congr ht b (c ≫ σ) _ _ e)


theorem pullbackCongr_app_symm {f f' : X ⟶ Y} (hf : f = f') (M : Y.Modules) :
    ((Scheme.Modules.pullbackCongr hf.symm).app M).symm =
      (Scheme.Modules.pullbackCongr hf).app M := by
  subst f'
  rfl

theorem kernelFrame_path {A C : Scheme.{0}} (σ : A ⟶ C)
    (b : Y ⟶ C) (a : X ⟶ Y) (p : X ⟶ C) (hp : a ≫ b = p)
    (e : unit Y ≅ (Scheme.Modules.pullback b).obj (ideal σ)) :
    kernelFrameIso σ b a p hp e = pathFrame a b p hp e := rfl

theorem commonFrame_identify (t : X ⟶ Y) (a : Y ⟶ Z) (b : Z ⟶ W)
    (s : Y ⟶ W) (hs : a ≫ b = s) {A B : Scheme.{0}} (u : X ⟶ A) (v : A ⟶ Z)
    (l : A ⟶ B) (c : X ⟶ B) (σ : B ⟶ W)
    (ht : t ≫ a = u ≫ v) (hv : v ≫ b = l ≫ σ) (hu : u ≫ l = c)
    (hg : t ≫ s = c ≫ σ) {M : W.Modules}
    (e : unit Z ≅ (Scheme.Modules.pullback b).obj M)
    (eg : unit Y ≅ (Scheme.Modules.pullback s).obj M)
    (el : (Scheme.Modules.pullback l).obj ((Scheme.Modules.pullback σ).obj M) ≅ unit A)
    (ec : (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback σ).obj M) ≅ unit X)
    (he : eg = pathFrame a b s hs e)
    (hel : el.symm = pathFrame v b (l ≫ σ) hv e ≪≫
      ((Scheme.Modules.pullbackComp l σ).app M).symm)
    (hec : ec.symm = pathFrame u l c hu el.symm) :
    pathFrame t s (c ≫ σ) hg eg ≪≫
      ((Scheme.Modules.pullbackComp c σ).app M).symm = ec.symm := by
  rw [he, commonFrame_paste t a b s hs u v l c σ ht hv hu hg e, ← hel, ← hec]

@[reassoc] theorem pullbackCongr_cancel {f f' : X ⟶ Y} (hf : f = f') (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr hf).hom.app M ≫
      (Scheme.Modules.pullbackCongr hf.symm).hom.app M = 𝟙 _ := by
  subst f'
  simp [Scheme.Modules.pullbackCongr]

@[reassoc] theorem multiply_pullback_inv (f : X ⟶ Y) (a : Γ(Y, ⊤)) :
    (GlobalConormal.unitPullbackIso f).inv ≫
      (Scheme.Modules.pullback f).map (Scalars.multiply Y a) =
    Scalars.multiply X (f.appTop a) ≫ (GlobalConormal.unitPullbackIso f).inv := by
  apply (cancel_mono (GlobalConormal.unitPullbackIso f).hom).mp
  rw [Category.assoc (obj := X.Modules), Scalars.multiply_pullback,
    Iso.inv_hom_id_assoc, Category.assoc (obj := X.Modules), Iso.inv_hom_id,
    Category.comp_id]

theorem sectionFrame_morphism {A C A' C' : Scheme.{0}} (σ : A ⟶ C) (τ : A' ⟶ C')
    (f : C' ⟶ C) (g : A' ⟶ A) (h : τ ≫ f = g ≫ σ)
    (e : unit C' ≅ (Scheme.Modules.pullback f).obj (ideal σ))
    (d : unit C' ≅ ideal τ) (a : Γ(C', ⊤))
    (he : e.hom ≫ Comparison.beta σ τ f g h = Scalars.multiply C' a ≫ d.hom) :
    (pathFrame τ f (g ≫ σ) h e ≪≫
      ((Scheme.Modules.pullbackComp g σ).app (ideal σ)).symm).hom ≫
        Comparison.conormalMap σ τ f g h =
    Scalars.multiply A' (τ.appTop a) ≫ (framePullback τ d).hom := by
  simp only [pathFrame, framePullback, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Comparison.conormalMap, Iso.app_inv, Functor.mapIso_hom,
    Category.assoc (obj := A'.Modules),
    Iso.inv_hom_id_app_assoc, pullbackCongr_cancel_assoc, Iso.hom_inv_id_app_assoc]
  change (GlobalConormal.unitPullbackIso τ).inv ≫
      (Scheme.Modules.pullback τ).map e.hom ≫
        (Scheme.Modules.pullback τ).map (Comparison.beta σ τ f g h) =
    Scalars.multiply A' (τ.appTop a) ≫ (GlobalConormal.unitPullbackIso τ).inv ≫
      (Scheme.Modules.pullback τ).map d.hom
  rw [← Functor.map_comp, he, Functor.map_comp, multiply_pullback_inv_assoc]

theorem oldFrame_morphism {A C A' C' : Scheme.{0}} (σ : A ⟶ C) (τ : A' ⟶ C')
    (f : C' ⟶ C) (g : A' ⟶ A) (h : τ ≫ f = g ≫ σ)
    (e : unit C' ≅ (Scheme.Modules.pullback f).obj (ideal σ))
    (d : unit C' ≅ ideal τ) (a : Γ(C', ⊤)) (b : Γ(A', ⊤))
    (ec : (Scheme.Modules.pullback g).obj (conormal σ) ≅ unit A')
    (he : e.hom ≫ Comparison.beta σ τ f g h = Scalars.multiply C' a ≫ d.hom)
    (hec : pathFrame τ f (g ≫ σ) h e ≪≫
      ((Scheme.Modules.pullbackComp g σ).app (ideal σ)).symm = ec.symm)
    (hab : τ.appTop a = b) :
    ec.inv ≫ Comparison.conormalMap σ τ f g h =
      Scalars.multiply A' b ≫ (framePullback τ d).hom := by
  rw [← Iso.symm_hom, ← hec, sectionFrame_morphism σ τ f g h e d a he, hab]

theorem pull_scaled_frame {M N : Y.Modules} (f : X ⟶ Y)
    (e : unit Y ≅ M) (d : unit Y ≅ N) (b : M ⟶ N) (a : Γ(Y, ⊤))
    (he : e.hom ≫ b = Scalars.multiply Y a ≫ d.hom) :
    (framePullback f e).hom ≫ (Scheme.Modules.pullback f).map b =
      Scalars.multiply X (f.appTop a) ≫ (framePullback f d).hom := by
  simp only [framePullback, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc (obj := X.Modules)]
  rw [← Functor.map_comp, he, Functor.map_comp, multiply_pullback_inv_assoc]

theorem oldFrame_beta_path {A C A' C' : Scheme.{0}} (σ : A ⟶ C) (τ : A' ⟶ C')
    (f : C' ⟶ C) (g : A' ⟶ A) (h : τ ≫ f = g ≫ σ)
    (e : unit C' ≅ (Scheme.Modules.pullback f).obj (ideal σ))
    (ec : (Scheme.Modules.pullback g).obj (conormal σ) ≅ unit A')
    (hec : pathFrame τ f (g ≫ σ) h e ≪≫
      ((Scheme.Modules.pullbackComp g σ).app (ideal σ)).symm = ec.symm) :
    ec.inv ≫ Comparison.conormalMap σ τ f g h =
      (framePullback τ e).hom ≫ (Scheme.Modules.pullback τ).map (Comparison.beta σ τ f g h) := by
  rw [← Iso.symm_hom, ← hec]
  simp only [pathFrame, framePullback, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Comparison.conormalMap, Iso.app_inv, Functor.mapIso_hom,
    Category.assoc (obj := A'.Modules), Iso.inv_hom_id_app_assoc,
    pullbackCongr_cancel_assoc, Iso.hom_inv_id_app_assoc]

def sectionImage {M : Y.Modules} (f : X ⟶ Y) (a : unit Y ⟶ M) :
    unit X ⟶ (Scheme.Modules.pullback f).obj M :=
  (GlobalConormal.unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map a

theorem sectionImage_scaled {M : Y.Modules} (f : X ⟶ Y)
    (d : unit Y ≅ M) (a : Γ(Y, ⊤)) :
    sectionImage f (Scalars.multiply Y a ≫ d.hom) =
      Scalars.multiply X (f.appTop a) ≫ (framePullback f d).hom := by
  simp only [sectionImage, framePullback, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp]
  rw [multiply_pullback_inv_assoc]

theorem oldFrame_beta_path_mapped {A C A' C' : Scheme.{0}} (σ : A ⟶ C) (τ : A' ⟶ C')
    (f : C' ⟶ C) (g : A' ⟶ A) (h : τ ≫ f = g ≫ σ)
    (e : unit C' ≅ (Scheme.Modules.pullback f).obj (ideal σ))
    (ec : (Scheme.Modules.pullback g).obj (conormal σ) ≅ unit A')
    (hec : pathFrame τ f (g ≫ σ) h e ≪≫
      ((Scheme.Modules.pullbackComp g σ).app (ideal σ)).symm = ec.symm) :
    ec.inv ≫ Comparison.conormalMap σ τ f g h =
      sectionImage τ (e.hom ≫ Comparison.beta σ τ f g h) := by
  rw [oldFrame_beta_path σ τ f g h e ec hec]
  simp only [sectionImage, framePullback, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc (obj := A'.Modules)]

section WholeCoefficientProducer
variable {A₀ C₀ A₁ C₁ A₂ C₂ : Scheme.{0}}
  (σ₀ : A₀ ⟶ C₀) (σ₁ : A₁ ⟶ C₁) (σ₂ : A₂ ⟶ C₂)
  (f₁ : C₁ ⟶ C₀) (g₁ : A₁ ⟶ A₀) (h₁ : σ₁ ≫ f₁ = g₁ ≫ σ₀)
  (f₂ : C₂ ⟶ C₁) (g₂ : A₂ ⟶ A₁) (h₂ : σ₂ ≫ f₂ = g₂ ≫ σ₁)
  (f : C₂ ⟶ C₀) (g : A₂ ⟶ A₀) (hf : f₂ ≫ f₁ = f) (hg : g₂ ≫ g₁ = g)
  (h : σ₂ ≫ f = g ≫ σ₀)
  (e₀ : unit C₁ ≅ (Scheme.Modules.pullback f₁).obj (ideal σ₀))
  (e₁ : unit C₁ ≅ ideal σ₁) (e₂ : unit C₂ ≅ ideal σ₂) (a : Γ(C₂, ⊤))
  (he₀ : e₀.hom ≫ Comparison.beta σ₀ σ₁ f₁ g₁ h₁ = e₁.hom)
  (he₁ : (Scheme.Modules.pullback f₂).map e₁.hom ≫ Comparison.beta σ₁ σ₂ f₂ g₂ h₂ =
    (GlobalConormal.unitPullbackIso f₂).hom ≫ Scalars.multiply C₂ a ≫ e₂.hom)
  (b : Γ(A₂, ⊤)) (ec : (Scheme.Modules.pullback g).obj (conormal σ₀) ≅ unit A₂)
  (hec : pathFrame σ₂ f (g ≫ σ₀) h (kernelFrameIso σ₀ f₁ f₂ f hf e₀) ≪≫
    ((Scheme.Modules.pullbackComp g σ₀).app (ideal σ₀)).symm = ec.symm)
  (hab : σ₂.appTop a = b)

include hg he₀ he₁ hec hab in
theorem actualWholeCoefficient :
    ec.inv ≫ Comparison.conormalMap σ₀ σ₂ f g h =
      Scalars.multiply A₂ b ≫ (framePullback σ₂ e₂).hom :=
  oldFrame_morphism σ₀ σ₂ f g h (kernelFrameIso σ₀ f₁ f₂ f hf e₀) e₂ a b ec
    (kernelFrameIso_beta σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂ f g hf hg h e₀ e₁ e₂ a he₀ he₁)
    hec hab
end WholeCoefficientProducer

theorem matching_inverse_iso {M : X.Modules} (e₀ eᵢ : M ≅ unit X)
    (u : Γ(X, ⊤)ˣ) (a : Γ(X, ⊤)) (hu : (u : Γ(X, ⊤)) = a)
    (h : eᵢ.inv = Scalars.multiply X a ≫ e₀.inv) :
    e₀.symm ≪≫ eᵢ = Scalars.multiplyIso X u⁻¹ := by
  apply Iso.ext
  apply (cancel_epi (Scalars.multiplyIso X u).hom).mp
  change Scalars.multiply X (u : Γ(X, ⊤)) ≫ (e₀.inv ≫ eᵢ.hom) =
    Scalars.multiply X (u : Γ(X, ⊤)) ≫ Scalars.multiply X (u⁻¹ : Γ(X, ⊤)ˣ)
  rw [hu, ← Category.assoc (obj := X.Modules), ← h, Iso.inv_hom_id,
    ← hu, Scalars.multiply_comp, Units.mul_inv, Scalars.multiply_one]

theorem unitIsoCoefficient_multiply (u : Γ(X, ⊤)ˣ) :
    unitIsoCoefficient (Scalars.multiplyIso X u) = u := by
  apply Units.ext
  change (Scalars.multiply X (u : Γ(X, ⊤))).app ⊤ (1 : Γ(X, ⊤)) = (u : Γ(X, ⊤))
  rw [Scalars.multiply_value, one_mul]
  change X.presheaf.map (𝟙 (op (⊤ : X.Opens))) (u : Γ(X, ⊤)) = (u : Γ(X, ⊤))
  rw [CategoryTheory.Functor.map_id]
  rfl

def comparedFrame (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (e : unit Y ≅ M) (c : (Scheme.Modules.pullback f).obj M ≅ N) : unit X ≅ N :=
  framePullback f e ≪≫ c

theorem comparedFrame_ratio (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (e₀ eᵢ : unit Y ≅ M) (c : (Scheme.Modules.pullback f).obj M ≅ N)
    (a : Γ(Y, ⊤)) (h : eᵢ.hom = Scalars.multiply Y a ≫ e₀.hom) :
    (comparedFrame f eᵢ c).hom =
      Scalars.multiply X (f.appTop a) ≫ (comparedFrame f e₀ c).hom := by
  simp only [comparedFrame, framePullback, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc (obj := X.Modules)]
  rw [h, Functor.map_comp]
  simp only [Category.assoc (obj := X.Modules)]
  rw [multiply_pullback_inv_assoc]

theorem unitIso_eq_multiply (a : unit X ≅ unit X) :
    a = Scalars.multiplyIso X (unitIsoCoefficient a) := by
  apply Iso.ext
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  change a.hom.app U r = (Scalars.multiply X (unitIsoCoefficient a : Γ(X, ⊤))).app U r
  rw [unitMapValue, Scalars.multiply_value]
  rfl

theorem comparedFrame_matching (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (eᵢ eₖ : unit Y ≅ M) (c : (Scheme.Modules.pullback f).obj M ≅ N) :
    comparedFrame f eᵢ c ≪≫ (comparedFrame f eₖ c).symm =
    Scalars.multiplyIso X
      (Units.map f.appTop.hom.toMonoidHom (unitIsoCoefficient (eᵢ ≪≫ eₖ.symm))) := by
  apply Iso.ext
  simp only [comparedFrame, framePullback, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc (obj := X.Modules),
    Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc]
  have he : eᵢ.hom ≫ eₖ.inv =
      Scalars.multiply Y (unitIsoCoefficient (eᵢ ≪≫ eₖ.symm) : Γ(Y, ⊤)) :=
    congrArg Iso.hom (unitIso_eq_multiply (eᵢ ≪≫ eₖ.symm))
  rw [he, Scalars.multiply_pullback, Iso.inv_hom_id_assoc]
  rfl

theorem comparedFrame_matching_units (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (eᵢ eₖ : unit Y ≅ M) (c : (Scheme.Modules.pullback f).obj M ≅ N) :
    unitIsoCoefficient (comparedFrame f eᵢ c ≪≫ (comparedFrame f eₖ c).symm) =
      Units.map f.appTop.hom.toMonoidHom (unitIsoCoefficient (eᵢ ≪≫ eₖ.symm)) := by
  rw [comparedFrame_matching]
  exact unitIsoCoefficient_multiply _

variable (K : Type) [Field K]
open WP.Geometry.ActualMarkedCoordinates WP.Geometry.SmoothParameterChanges

/-- Literal inverse of the unchanged OLD psi_chartFrame, with its real parent principal frame. -/
theorem oldPsiFrame_inverse (i : Fin 3) (j : Fin 4) :
    (GlobalConormal.psi_chartFrame K i j).symm =
    pathFrame (GlobalConormal.evalSection K i j) (GlobalConormal.markedChart K i j)
      (GlobalConormal.localBase K i ≫ GlobalFourMarked.sectionMap K j)
      (GlobalConormal.markedChart_section K i j) (parentIdealFrame K i j) ≪≫
      ((Scheme.Modules.pullbackComp (GlobalConormal.localBase K i)
        (GlobalFourMarked.sectionMap K j)).app (GlobalConormal.singleIdeal K j)).symm := by
  simp only [GlobalConormal.psi_chartFrame, pathFrame, framePullback, parentIdealFrame,
    Iso.trans_symm, Iso.symm_symm_eq, ← Functor.mapIso_symm, Iso.trans_assoc]
  rw [pullbackCongr_app_symm (GlobalConormal.markedChart_section K i j)]

/-- Literal inverse of the OLD commonPsiFrame: the true rho_i pullback, with stock kappa. -/
theorem oldCommonFrame_inverse (i : Fin 3) (j : Fin 4) :
    (GlobalConormal.commonPsiFrame K i j).symm =
    pathFrame (GlobalConormal.commonBaseMap K i)
      (GlobalConormal.localBase K i)
      (ThreePatchBase.commonToLine K) (GlobalConormal.commonBaseMap_triangle K i)
      (GlobalConormal.psi_chartFrame K i j).symm := by
  simp only [GlobalConormal.commonPsiFrame, pathFrame, framePullback,
    Iso.trans_symm, Iso.symm_symm_eq, ← Functor.mapIso_symm, Iso.trans_assoc]
  rw [pullbackCongr_app_symm (GlobalConormal.commonBaseMap_triangle K i)]

/-- Descend the real source-chart frame to the SAME old intrinsic candidate. -/
def sectionFrame (i : Fin 3) (j : Fin 4) :
    unit (CommonBase K) ≅ (Scheme.Modules.pullback (ThreePatchBase.commonToLine K)).obj
      (GlobalConormal.psiCandidate K j) :=
  pathFrame (sourceMark K j) (globalMap K j)
    (ThreePatchBase.commonToLine K ≫ GlobalFourMarked.sectionMap K j)
    (globalMark_square K j) (globalFrame K i j) ≪≫
      ((Scheme.Modules.pullbackComp (ThreePatchBase.commonToLine K)
        (GlobalFourMarked.sectionMap K j)).app (GlobalConormal.singleIdeal K j)).symm

/-- The OLD commonPsiFrame inverse, via actual rho and delta triangles. -/
theorem sectionFrame_old (i : Fin 3) (j : Fin 4) : type_of% (
  commonFrame_identify (sourceMark K j) (fullCurveMap K i j)
    (GlobalConormal.markedChart K i j) (globalMap K j) (fullCurveMap_global K i j)
    (GlobalConormal.commonBaseMap K i) (GlobalConormal.evalSection K i j)
    (GlobalConormal.localBase K i) (ThreePatchBase.commonToLine K)
    (GlobalFourMarked.sectionMap K j) (fullMark_square K i j)
    (GlobalConormal.markedChart_section K i j) (GlobalConormal.commonBaseMap_triangle K i)
    (globalMark_square K j) (parentIdealFrame K i j) (globalFrame K i j)
    (GlobalConormal.psi_chartFrame K i j) (GlobalConormal.commonPsiFrame K i j)
    (kernelFrame_path (GlobalFourMarked.sectionMap K j) (GlobalConormal.markedChart K i j)
      (fullCurveMap K i j) (globalMap K j) (fullCurveMap_global K i j) (parentIdealFrame K i j))
    (oldPsiFrame_inverse K i j) (oldCommonFrame_inverse K i j)) :=
  commonFrame_identify (sourceMark K j) (fullCurveMap K i j)
    (GlobalConormal.markedChart K i j) (globalMap K j) (fullCurveMap_global K i j)
    (GlobalConormal.commonBaseMap K i) (GlobalConormal.evalSection K i j)
    (GlobalConormal.localBase K i) (ThreePatchBase.commonToLine K)
    (GlobalFourMarked.sectionMap K j) (fullMark_square K i j)
    (GlobalConormal.markedChart_section K i j) (GlobalConormal.commonBaseMap_triangle K i)
    (globalMark_square K j) (parentIdealFrame K i j) (globalFrame K i j)
    (GlobalConormal.psi_chartFrame K i j) (GlobalConormal.commonPsiFrame K i j)
    (kernelFrame_path (GlobalFourMarked.sectionMap K j) (GlobalConormal.markedChart K i j)
      (fullCurveMap K i j) (globalMap K j) (fullCurveMap_global K i j) (parentIdealFrame K i j))
    (oldPsiFrame_inverse K i j) (oldCommonFrame_inverse K i j)


/-- The original conormalMap path, independently of its coefficient computation. -/
theorem oldCommonFrame_beta_path (i : Fin 3) (j : Fin 4) : type_of% (
  oldFrame_beta_path (GlobalFourMarked.sectionMap K j) (sourceMark K j)
    (globalMap K j) (ThreePatchBase.commonToLine K) (globalMark_square K j)
    (globalFrame K i j) (GlobalConormal.commonPsiFrame K i j) (sectionFrame_old K i j)) :=
  oldFrame_beta_path (GlobalFourMarked.sectionMap K j) (sourceMark K j)
    (globalMap K j) (ThreePatchBase.commonToLine K) (globalMark_square K j)
    (globalFrame K i j) (GlobalConormal.commonPsiFrame K i j) (sectionFrame_old K i j)

/-- Keep the composite map intact: no intermediate global pullback object is expanded. -/
theorem oldCommonFrame_beta_path_mapped (i : Fin 3) (j : Fin 4) : type_of% (
  oldFrame_beta_path_mapped (GlobalFourMarked.sectionMap K j) (sourceMark K j)
    (globalMap K j) (ThreePatchBase.commonToLine K) (globalMark_square K j)
    (globalFrame K i j) (GlobalConormal.commonPsiFrame K i j) (sectionFrame_old K i j)) :=
  oldFrame_beta_path_mapped (GlobalFourMarked.sectionMap K j) (sourceMark K j)
    (globalMap K j) (ThreePatchBase.commonToLine K) (globalMark_square K j)
    (globalFrame K i j) (GlobalConormal.commonPsiFrame K i j) (sectionFrame_old K i j)

/-- The genuine functorial image of the already proved whole global kernel equation. -/
theorem sectionImage_globalFrame_beta (i : Fin 3) (j : Fin 4) : type_of% (
  congrArg (sectionImage (sourceMark K j)) (globalFrame_beta K i j)) :=
  congrArg (sectionImage (sourceMark K j)) (globalFrame_beta K i j)

/-- Scalar naturality on the independent local single-kernel frame. -/
theorem sectionImage_source_scalar (i : Fin 3) (j : Fin 4) : type_of% (
  sectionImage_scaled (sourceMark K j) (sourceFrame K j) (factorSection K i j)) :=
  sectionImage_scaled (sourceMark K j) (sourceFrame K j) (factorSection K i j)

/-- The OLD common frame image under the ORIGINAL conormalMap has the computed factor. -/
theorem oldCommonFrame_coefficient (i : Fin 3) (j : Fin 4) : type_of% (
  actualWholeCoefficient (GlobalFourMarked.sectionMap K j) (aMark K i j) (sourceMark K j)
    (GlobalConormal.markedChart K i j) (GlobalConormal.localBase K i)
      (originalMark_square K i j)
    (fullCurveMap K i j) (coefficientBase K i) (fullMark_square K i j)
    (globalMap K j) (ThreePatchBase.commonToLine K) (fullCurveMap_global K i j)
    (GlobalConormal.commonBaseMap_triangle K i) (globalMark_square K j)
    (parentIdealFrame K i j)
    (PolynomialKernel.frame (GlobalConormal.MarkedRing K)
      (GlobalConormal.safeValue K (labelPermutation i j))) (sourceFrame K j)
    (factorSection K i j) (parentIdealFrame_whole K i j) (fullBeta_frame K i j)
    ((Scheme.ΓSpecIso (CommRingCat.of (B K))).inv (computedRatio K i j))
    (GlobalConormal.commonPsiFrame K i j) (sectionFrame_old K i j)
    (factorSection_at_mark K i j)) :=
  actualWholeCoefficient (GlobalFourMarked.sectionMap K j) (aMark K i j) (sourceMark K j)
    (GlobalConormal.markedChart K i j) (GlobalConormal.localBase K i)
      (originalMark_square K i j)
    (fullCurveMap K i j) (coefficientBase K i) (fullMark_square K i j)
    (globalMap K j) (ThreePatchBase.commonToLine K) (fullCurveMap_global K i j)
    (GlobalConormal.commonBaseMap_triangle K i) (globalMark_square K j)
    (parentIdealFrame K i j)
    (PolynomialKernel.frame (GlobalConormal.MarkedRing K)
      (GlobalConormal.safeValue K (labelPermutation i j))) (sourceFrame K j)
    (factorSection K i j) (parentIdealFrame_whole K i j) (fullBeta_frame K i j)
    ((Scheme.ΓSpecIso (CommRingCat.of (B K))).inv (computedRatio K i j))
    (GlobalConormal.commonPsiFrame K i j) (sectionFrame_old K i j)
    (factorSection_at_mark K i j)

abbrev ratioSection (i : Fin 3) (j : Fin 4) : Γ(CommonBase K, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (B K))).inv (computedRatio K i j)

theorem ratioSection_zero (j : Fin 4) : ratioSection K 0 j = 1 :=
  map_one (Scheme.ΓSpecIso (CommRingCat.of (B K))).inv.hom

/-- The ratio is proved for the unchanged OLD common frames. -/
theorem oldCommonFrame_ratio (i : Fin 3) (j : Fin 4) : type_of% (
  scaled_frames_compare (GlobalConormal.commonPsiFrame K 0 j).symm
    (GlobalConormal.commonPsiFrame K i j).symm
    (framePullback (sourceMark K j) (sourceFrame K j))
    (Comparison.conormalMap (GlobalFourMarked.sectionMap K j) (sourceMark K j)
      (globalMap K j) (ThreePatchBase.commonToLine K) (globalMark_square K j))
    (ratioSection K 0 j) (ratioSection K i j)
    (oldCommonFrame_coefficient K 0 j) (oldCommonFrame_coefficient K i j)
    (ratioSection_zero K j)) :=
  scaled_frames_compare (GlobalConormal.commonPsiFrame K 0 j).symm
    (GlobalConormal.commonPsiFrame K i j).symm
    (framePullback (sourceMark K j) (sourceFrame K j))
    (Comparison.conormalMap (GlobalFourMarked.sectionMap K j) (sourceMark K j)
      (globalMap K j) (ThreePatchBase.commonToLine K) (globalMark_square K j))
    (ratioSection K 0 j) (ratioSection K i j)
    (oldCommonFrame_coefficient K 0 j) (oldCommonFrame_coefficient K i j)
    (ratioSection_zero K j)

theorem computedRatio_isUnit (i : Fin 3) (j : Fin 4) : IsUnit (computedRatio K i j) := by
  rw [← factor_at_section]
  exact (factor_isUnit K i j).map (sectionRing K j)

def computedRatioUnit (i : Fin 3) (j : Fin 4) : (B K)ˣ := (computedRatio_isUnit K i j).unit

def ratioUnit (i : Fin 3) (j : Fin 4) : Γ(CommonBase K, ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of (B K))).inv.hom.toMonoidHom (computedRatioUnit K i j)

theorem ratioUnit_coe (i : Fin 3) (j : Fin 4) :
    (ratioUnit K i j : Γ(CommonBase K, ⊤)) = ratioSection K i j :=
  congrArg (Scheme.ΓSpecIso (CommRingCat.of (B K))).inv (computedRatio_isUnit K i j).unit_spec

/-- The OLD matching transition has the inverse coefficient, as an entire map. -/
theorem oldMatching_inverse (i : Fin 3) (j : Fin 4) : type_of% (
  matching_inverse_iso (GlobalConormal.commonPsiFrame K 0 j)
    (GlobalConormal.commonPsiFrame K i j) (ratioUnit K i j) (ratioSection K i j)
    (ratioUnit_coe K i j) (oldCommonFrame_ratio K i j)) :=
  matching_inverse_iso (GlobalConormal.commonPsiFrame K 0 j)
    (GlobalConormal.commonPsiFrame K i j) (ratioUnit K i j) (ratioSection K i j)
    (ratioUnit_coe K i j) (oldCommonFrame_ratio K i j)

theorem oldMatchingUnit_inverse (i : Fin 3) (j : Fin 4) :
    GlobalConormal.matchingUnit K 0 i j = (ratioUnit K i j)⁻¹ := by
  change unitIsoCoefficient ((GlobalConormal.commonPsiFrame K 0 j).symm ≪≫
    GlobalConormal.commonPsiFrame K i j) = _
  rw [oldMatching_inverse]
  exact unitIsoCoefficient_multiply _

/-- These units express the proved actual ratios; they do not define a replacement line. -/
def coefficientUnits (i : Fin 3) (j : Fin 4) : (B K)ˣ :=
  ![1, ![parameterUnit K 0, parameterUnit K 0, -1, -1] j,
    ![-1, parameterUnit K 0, parameterUnit K 0 * (subOneParameterUnit K)⁻¹,
      -(subOneParameterUnit K)⁻¹] j] i

theorem coefficientUnits_value (i : Fin 3) (j : Fin 4) :
    (coefficientUnits K i j : B K) = computedRatio K i j := by
  fin_cases i <;> fin_cases j <;>
    simp [coefficientUnits, computedRatio, parameterUnit_coe, parameterValue]

theorem ratioUnit_named (i : Fin 3) (j : Fin 4) :
    ratioUnit K i j = Units.map (Scheme.ΓSpecIso (CommRingCat.of (B K))).inv.hom.toMonoidHom
      (coefficientUnits K i j) := by
  apply Units.ext
  rw [ratioUnit_coe]
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of (B K))).inv
    (coefficientUnits_value K i j).symm

/-- The original labels give the inverse (T,T,-1,-1) matching table. -/
theorem reciprocal_matching_table (j : Fin 4) :
    GlobalConormal.matchingUnit K 0 1 j =
      Units.map (Scheme.ΓSpecIso (CommRingCat.of (B K))).inv.hom.toMonoidHom
        (![ (parameterUnit K 0)⁻¹, (parameterUnit K 0)⁻¹, -1, -1] j) := by
  rw [oldMatchingUnit_inverse, ratioUnit_named]
  fin_cases j <;> rfl

/-- The original labels give (-1,T^-1,(T-1)/T,-(T-1)), including characteristic two. -/
theorem reflected_matching_table (j : Fin 4) :
    GlobalConormal.matchingUnit K 0 2 j =
      Units.map (Scheme.ΓSpecIso (CommRingCat.of (B K))).inv.hom.toMonoidHom
        (![-1, (parameterUnit K 0)⁻¹,
          subOneParameterUnit K * (parameterUnit K 0)⁻¹, -subOneParameterUnit K] j) := by
  rw [oldMatchingUnit_inverse, ratioUnit_named]
  fin_cases j <;> rfl

/-- Every ordered pair is computed for the OLD matchingUnit on the same four labels. -/
theorem all_matching_units (i k : Fin 3) (j : Fin 4) :
    GlobalConormal.matchingUnit K i k j = ratioUnit K i j * (ratioUnit K k j)⁻¹ := by
  calc
    GlobalConormal.matchingUnit K i k j =
        (GlobalConormal.matchingUnit K 0 i j)⁻¹ *
          (GlobalConormal.matchingUnit K 0 i j * GlobalConormal.matchingUnit K i k j) := by
      simp
    _ = (GlobalConormal.matchingUnit K 0 i j)⁻¹ * GlobalConormal.matchingUnit K 0 k j := by
      rw [GlobalConormal.matchingUnit_cocycle]
    _ = ratioUnit K i j * (ratioUnit K k j)⁻¹ := by
      rw [oldMatchingUnit_inverse, oldMatchingUnit_inverse, inv_inv]

/-- Whole map on every open: the entries compute the actual intrinsic matching arrows. -/
theorem all_matching_maps (i k : Fin 3) (j : Fin 4) (U : (CommonBase K).Opens)
    (r : Γ(CommonBase K, U)) :
    (GlobalConormal.matchingTransition K i k j).hom.app U r =
      r * (CommonBase K).presheaf.map (homOfLE le_top).op
        (ratioUnit K i j * (ratioUnit K k j)⁻¹ : Γ(CommonBase K, ⊤)ˣ) := by
  rw [GlobalConormal.matchingUnit_whole, all_matching_units]

section ArbitraryScheme
variable {T : Scheme.{0}} (h : T ⟶ CommonBase K)

/-- The comparison is the OLD canonical map to the independently defined literal PB candidate. -/
def testComparison (j : Fin 4) :
    (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback (ThreePatchBase.commonToLine K)).obj
      (GlobalConormal.psiCandidate K j)) ≅
        GlobalConormal.changedPsiCandidate K (h ≫ ThreePatchBase.commonToLine K) j :=
  (Scheme.Modules.pullbackComp h (ThreePatchBase.commonToLine K)).app
      (GlobalConormal.psiCandidate K j) ≪≫
    GlobalConormal.BaseChange.changedPsiIso K (h ≫ ThreePatchBase.commonToLine K) j

def testFrame (i : Fin 3) (j : Fin 4) : unit T ≅
    GlobalConormal.changedPsiCandidate K (h ≫ ThreePatchBase.commonToLine K) j :=
  comparedFrame h (GlobalConormal.commonPsiFrame K i j).symm (testComparison K h j)

/-- Whole hom retains the literal original changedPsiComparison arrow. -/
theorem testFrame_literal (i : Fin 3) (j : Fin 4) :
    (testFrame K h i j).hom =
    (GlobalConormal.unitPullbackIso h).inv ≫
      (Scheme.Modules.pullback h).map (GlobalConormal.commonPsiFrame K i j).inv ≫
        (Scheme.Modules.pullbackComp h (ThreePatchBase.commonToLine K)).hom.app
          (GlobalConormal.psiCandidate K j) ≫
        GlobalConormal.changedPsiComparison K (h ≫ ThreePatchBase.commonToLine K) j := by
  simp only [testFrame, testComparison, comparedFrame, framePullback, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, GlobalConormal.BaseChange.changedPsiIso_hom,
    Category.assoc (obj := T.Modules), Iso.app_hom]

/-- The proved OLD frame ratio is transported to actual literal-PB single kernels. -/
theorem testFrame_ratio (i : Fin 3) (j : Fin 4) : type_of% (
  comparedFrame_ratio h (GlobalConormal.commonPsiFrame K 0 j).symm
    (GlobalConormal.commonPsiFrame K i j).symm (testComparison K h j)
    (ratioSection K i j) (oldCommonFrame_ratio K i j)) :=
  comparedFrame_ratio h (GlobalConormal.commonPsiFrame K 0 j).symm
    (GlobalConormal.commonPsiFrame K i j).symm (testComparison K h j)
    (ratioSection K i j) (oldCommonFrame_ratio K i j)

/-- Both paths use the original comparison; this is stronger than its IsIso property. -/
theorem testFrame_two_paths (i : Fin 3) (j : Fin 4) :
    (GlobalConormal.unitPullbackIso h).inv ≫
      (Scheme.Modules.pullback h).map (GlobalConormal.commonPsiFrame K i j).inv ≫
        (Scheme.Modules.pullbackComp h (ThreePatchBase.commonToLine K)).hom.app
          (GlobalConormal.psiCandidate K j) ≫
        GlobalConormal.changedPsiComparison K (h ≫ ThreePatchBase.commonToLine K) j =
    Scalars.multiply T (h.appTop (ratioSection K i j)) ≫
      (GlobalConormal.unitPullbackIso h).inv ≫
        (Scheme.Modules.pullback h).map (GlobalConormal.commonPsiFrame K 0 j).inv ≫
          (Scheme.Modules.pullbackComp h (ThreePatchBase.commonToLine K)).hom.app
            (GlobalConormal.psiCandidate K j) ≫
          GlobalConormal.changedPsiComparison K (h ≫ ThreePatchBase.commonToLine K) j := by
  exact (testFrame_literal K h i j).symm.trans ((testFrame_ratio K h i j).trans
    (congrArg (fun a => Scalars.multiply T (h.appTop (ratioSection K i j)) ≫ a)
      (testFrame_literal K h 0 j)))

/-- Actual matching of the new independently defined candidate, through the same canonical map. -/
def testMatchingIso (i k : Fin 3) (j : Fin 4) : unit T ≅ unit T :=
  testFrame K h i j ≪≫ (testFrame K h k j).symm

def testMatchingUnit (i k : Fin 3) (j : Fin 4) : Γ(T, ⊤)ˣ :=
  unitIsoCoefficient (testMatchingIso K h i k j)

theorem testMatchingUnit_natural (i k : Fin 3) (j : Fin 4) :
    testMatchingUnit K h i k j =
      Units.map h.appTop.hom.toMonoidHom (GlobalConormal.matchingUnit K i k j) :=
  comparedFrame_matching_units h (GlobalConormal.commonPsiFrame K i j).symm
    (GlobalConormal.commonPsiFrame K k j).symm (testComparison K h j)

/-- Every open of every Scheme, including nonaffine and nonreduced test schemes. -/
theorem testMatching_whole (i k : Fin 3) (j : Fin 4) (U : T.Opens) (r : Γ(T, U)) :
    (testMatchingIso K h i k j).hom.app U r =
      r * T.presheaf.map (homOfLE le_top).op
        (Units.map h.appTop.hom.toMonoidHom (GlobalConormal.matchingUnit K i k j) : Γ(T, ⊤)ˣ) := by
  rw [unitMapValue]
  change r * T.presheaf.map (homOfLE le_top).op (testMatchingUnit K h i k j : Γ(T, ⊤)) = _
  rw [testMatchingUnit_natural]

theorem testMatching_cocycle (i k l : Fin 3) (j : Fin 4) :
    testMatchingUnit K h i k j * testMatchingUnit K h k l j = testMatchingUnit K h i l j := by
  rw [testMatchingUnit_natural, testMatchingUnit_natural, testMatchingUnit_natural,
    ← map_mul, GlobalConormal.matchingUnit_cocycle]

end ArbitraryScheme

/-- The tests above apply on the actual common overlap after every base map to the original P1. -/
theorem arbitraryScheme_overlap_matching {T : Scheme.{0}}
    (g : T ⟶ ProjectiveNodeComponents.projectiveLine K) (i k : Fin 3) (j : Fin 4) :
    testMatchingUnit K (pullback.snd g (ThreePatchBase.commonToLine K)) i k j =
      Units.map (pullback.snd g (ThreePatchBase.commonToLine K)).appTop.hom.toMonoidHom
        (GlobalConormal.matchingUnit K i k j) :=
  testMatchingUnit_natural K (pullback.snd g (ThreePatchBase.commonToLine K)) i k j

theorem arbitraryScheme_overlap_triangle {T : Scheme.{0}}
    (g : T ⟶ ProjectiveNodeComponents.projectiveLine K) :
    pullback.fst g (ThreePatchBase.commonToLine K) ≫ g =
      pullback.snd g (ThreePatchBase.commonToLine K) ≫ ThreePatchBase.commonToLine K :=
  pullback.condition

end WP.Geometry.IntrinsicConormalMatching.Coherence
