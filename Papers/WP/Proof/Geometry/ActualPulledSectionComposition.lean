import Papers.WP.Proof.Geometry.ActualIntrinsicMatchingBaseChange
import Papers.WP.Proof.Geometry.ActualPulledLineSectionValue
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameAdjoint
import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-! Whole sections retain their genuine composition through an inverse-image path. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.GlobalConormal

namespace WP.Geometry.IntrinsicConormalMatching.Coherence

variable {X Y Z : Scheme.{0}}

@[reassoc] theorem sectionImage_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    {M : Z.Modules} (s : unit Z ⟶ M) :
    sectionImage f (sectionImage g s) ≫ (Scheme.Modules.pullbackComp f g).hom.app M =
      sectionImage (f ≫ g) s := by
  simp only [sectionImage, Functor.map_comp, Category.assoc]
  rw [← Functor.comp_map, (Scheme.Modules.pullbackComp f g).hom.naturality,
    unitPullback_inv_comp_assoc]

@[reassoc] theorem sectionImage_comp_inv (f : X ⟶ Y) (g : Y ⟶ Z)
    {M : Z.Modules} (s : unit Z ⟶ M) :
    sectionImage (f ≫ g) s ≫ (Scheme.Modules.pullbackComp f g).inv.app M =
      sectionImage f (sectionImage g s) := by
  apply (cancel_mono ((Scheme.Modules.pullbackComp f g).hom.app M)).mp
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, sectionImage_comp]

@[reassoc] theorem sectionImage_congr {f g : X ⟶ Y} (h : f = g)
    {M : Y.Modules} (s : unit Y ⟶ M) :
    sectionImage f s ≫ (Scheme.Modules.pullbackCongr h).hom.app M = sectionImage g s := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id]

@[reassoc] theorem sectionImage_post (f : X ⟶ Y) {M N : Y.Modules}
    (s : unit Y ⟶ M) (c : M ⟶ N) :
    sectionImage f s ≫ (Scheme.Modules.pullback f).map c = sectionImage f (s ≫ c) := by
  simp only [sectionImage, Functor.map_comp, Category.assoc]

/-- The true section follows the literal identification of two inverse
image paths having the same original composite scheme morphism. -/
@[reassoc] theorem sectionImage_inverseImagePath {W : Scheme.{0}}
    (f₁ : W ⟶ Z) (f₂ : X ⟶ W) (g₁ : Y ⟶ Z) (g₂ : X ⟶ Y)
    (h : g₂ ≫ g₁ = f₂ ≫ f₁) {M : Z.Modules} (t : unit Z ⟶ M) :
    sectionImage g₂ (sectionImage g₁ t) ≫
        (WP.Geometry.ModuleHomSheaf.Pullback.inverseImagePathIso f₁ f₂ g₁ g₂ h).hom.app M =
      sectionImage f₂ (sectionImage f₁ t) := by
  change sectionImage g₂ (sectionImage g₁ t) ≫
      ((Scheme.Modules.pullbackComp g₂ g₁).hom.app M ≫
        (Scheme.Modules.pullbackCongr h).hom.app M ≫
        (Scheme.Modules.pullbackComp f₂ f₁).inv.app M) = _
  rw [sectionImage_comp_assoc, sectionImage_congr_assoc, sectionImage_comp_inv]

/-- Read the same genuine section in a frame after the actual scheme pullback. -/
theorem sectionImage_frame_value (f : X ⟶ Y) {M : Y.Modules}
    (s : unit Y ⟶ M) (e : M ≅ unit Y) :
    (sectionImage f s ≫ (Scheme.Modules.pullback f).map e.hom ≫
      (unitPullbackIso f).hom).app ⊤ (1 : Γ(X, ⊤)) =
    f.appTop ((s ≫ e.hom).app ⊤ (1 : Γ(Y, ⊤))) := by
  rw [← Category.assoc, sectionImage_post]
  change (((unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map (s ≫ e.hom)) ≫
    (unitPullbackIso f).hom).app ⊤ (1 : Γ(X, ⊤)) = _
  rw [Category.assoc, actualPulledSectionValue]
  have h : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (unitPullbackIso f).hom =
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    Equiv.apply_symm_apply _ _
  rw [h]
  rfl

end WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.Geometry.GlobalConormal

open WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.ModuleHomSheaf.Pullback

variable {X Y : Scheme.{0}} {M : Y.Modules}

/-- A local coefficient, read in an original open frame, gives the
value of the same pulled section under every probe through that open. -/
theorem actualPulledSectionValue_openFrame (U : Y.Opens) (g : X ⟶ U.toScheme)
    (s : unit Y ⟶ M) (r : M.restrict U.ι ⟶ unit U.toScheme) :
    let f := g ≫ U.ι
    let e := Scheme.Modules.restrictFunctorIsoPullback U.ι
    let c := (Scheme.Modules.pullbackComp g U.ι).inv.app M ≫
      (Scheme.Modules.pullback g).map (e.inv.app M ≫ r) ≫ (unitPullbackIso g).hom
    (sectionImage f s ≫ c).app ⊤ (1 : Γ(X, ⊤)) =
      g.app (U.ι ⁻¹ᵁ ⊤) (r.app (U.ι ⁻¹ᵁ ⊤)
        (M.presheaf.map (homOfLE (U.ι.image_preimage_le ⊤)).op
          (s.app ⊤ (1 : Γ(Y, ⊤))))) := by
  intro f e c
  let d := (unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map s ≫ c
  have hImage : sectionImage f s ≫ c = d := Category.assoc _ _ _
  have hValue := (congrArg (fun k : unit X ⟶ unit X => k.app ⊤ (1 : Γ(X, ⊤))) hImage).trans
    (actualPulledSectionValue f s c)
  refine hValue.trans ?_
  let x : Γ(M, ⊤) := s.app ⊤ (1 : Γ(Y, ⊤))
  change ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ U.ι)).homEquiv M (unit X) c).app ⊤
      x = _
  have h := actualOpenFrame_pullback_adjoint U.ι g r (𝟙 (unit X))
  simp only [Category.comp_id] at h
  have h' : (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ U.ι)).homEquiv M (unit X) c =
      _ := h
  have hApp := congrArg
    (fun k : M ⟶ (Scheme.Modules.pushforward (g ≫ U.ι)).obj (unit X) => k.app ⊤ x) h'
  refine hApp.trans ?_
  rfl

/-- The actual ratio of two sections on an original framed open
determines their entire pulled section arrows along that open. -/
theorem actualPulledSection_openFrame_ratio (U : Y.Opens) (g : X ⟶ U.toScheme)
    (s t : unit Y ⟶ M) (r : M.restrict U.ι ≅ unit U.toScheme)
    (a : Γ(U.toScheme, U.ι ⁻¹ᵁ ⊤))
    (h : r.hom.app (U.ι ⁻¹ᵁ ⊤) (M.presheaf.map (homOfLE (U.ι.image_preimage_le ⊤)).op
          (s.app ⊤ (1 : Γ(Y, ⊤)))) =
        a * (show Γ(U.toScheme, U.ι ⁻¹ᵁ ⊤) from
          r.hom.app (U.ι ⁻¹ᵁ ⊤) (M.presheaf.map (homOfLE (U.ι.image_preimage_le ⊤)).op
            (t.app ⊤ (1 : Γ(Y, ⊤)))))) :
    sectionImage (g ≫ U.ι) s = Scalars.multiply X (g.app (U.ι ⁻¹ᵁ ⊤) a) ≫
      sectionImage (g ≫ U.ι) t := by
  let f := g ≫ U.ι
  let e := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M
  let R := ((Scheme.Modules.pullbackComp g U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback g).mapIso (e.symm ≪≫ r) ≪≫ unitPullbackIso g
  let V := U.ι ⁻¹ᵁ (⊤ : Y.Opens)
  let gTop : Γ(U.toScheme, V) →+* Γ(X, ⊤) := (g.app V).hom
  let b : Γ(X, ⊤) := gTop a
  let σ := Scalars.multiply X b
  let u := sectionImage f s ≫ R.hom
  let v := sectionImage f t ≫ R.hom
  apply (cancel_mono R.hom).mp
  rw [Category.assoc]
  change u = σ ≫ v
  apply ((WP.Geometry.ModuleHomSheaf.Gluing.globalHomEquiv X (unit X) (unit X)).symm).injective
  apply (WP.Geometry.ModuleHomSheaf.unitSectionEquiv X (unit X) ⊤).injective
  change u.app ⊤ (1 : Γ(X, ⊤)) = v.app ⊤ (σ.app ⊤ (1 : Γ(X, ⊤)))
  have hσ : σ.app ⊤ (1 : Γ(X, ⊤)) = b := by
    change (Scalars.multiply X b).app ⊤ (1 : Γ(X, ⊤)) = b
    rw [Scalars.multiply_value, one_mul]
    change X.presheaf.map (𝟙 (op ⊤)) b = b
    rw [X.presheaf.map_id, CommRingCat.id_apply]
  have hv : v.app ⊤ b = b * (show Γ(X, ⊤) from v.app ⊤ (1 : Γ(X, ⊤))) := by
    have hmul := Scheme.Modules.Hom.app_smul (U := ⊤) v b (1 : Γ(X, ⊤))
    change v.app ⊤ (b * (1 : Γ(X, ⊤))) =
      b * (show Γ(X, ⊤) from v.app ⊤ (1 : Γ(X, ⊤))) at hmul
    simpa only [mul_one] using hmul
  let z (k : unit Y ⟶ M) : Γ(U.toScheme, V) :=
    r.hom.app V (M.presheaf.map (homOfLE (U.ι.image_preimage_le ⊤)).op
      (k.app ⊤ (1 : Γ(Y, ⊤))))
  have hs := actualPulledSectionValue_openFrame U g s r.hom
  have ht := actualPulledSectionValue_openFrame U g t r.hom
  change u.app ⊤ (1 : Γ(X, ⊤)) = gTop (z s) at hs
  change v.app ⊤ (1 : Γ(X, ⊤)) = gTop (z t) at ht
  change z s = a * z t at h
  calc
    _ = gTop (z s) := hs
    _ = b * gTop (z t) := (congrArg gTop h).trans (map_mul gTop a (z t))
    _ = b * (show Γ(X, ⊤) from v.app ⊤ (1 : Γ(X, ⊤))) :=
      congrArg (fun q : Γ(X, ⊤) => b * q) ht.symm
    _ = v.app ⊤ b := hv.symm
    _ = _ := congrArg (fun q : Γ(X, ⊤) => v.app ⊤ q) hσ.symm

end WP.Geometry.GlobalConormal
