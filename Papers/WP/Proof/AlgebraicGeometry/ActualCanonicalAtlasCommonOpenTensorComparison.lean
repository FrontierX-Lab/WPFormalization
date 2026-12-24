import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasCommonOpenDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalCommonOpenPullbackSections
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasTensorDerivativeOnSubopen
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalSheafFundamentalDetection

/-! The actual affine chart of a common-open canonical comparison is
the original extension comparison of the two coefficient modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X Y S : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [S.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of K)} (f : Y ⟶ X) (i : S ⟶ Y)
  [IsOpenImmersion i] [IsOpenImmersion (i ≫ f)]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame (f ≫ p) y)
  (H : ∀ s : S, ActualRelativeCanonicalModuleFrame (i ≫ f ≫ p) s)
  (x : X) (y : Y) {T : Type} [CommRing T] [Algebra K T]
  (k : Spec (CommRingCat.of T) ⟶ S) [IsOpenImmersion k]
  [Algebra (F x).ring T] [Algebra (G y).ring T]
  (a : (F x).ring ⟶ CommRingCat.of T) (b : (G y).ring ⟶ CommRingCat.of T)
  (ha : a.hom = algebraMap (F x).ring T) (hb : b.hom = algebraMap (G y).ring T)
  (hA : k ≫ i ≫ f = Spec.map a ≫ (F x).toOriginal)
  (hB : k ≫ i = Spec.map b ≫ (G y).toOriginal)

private abbrev qF := k ≫ i ≫ f
private abbrev qG := k ≫ i
private abbrev MF := actualCanonicalModuleAtlasLine F
private abbrev MG := actualCanonicalModuleAtlasLine G
private abbrev EF :=
  actualCanonicalModuleAtlasLine_openImmersionIso (i ≫ f) (Category.assoc i f p) F H
private abbrev EG := actualCanonicalModuleAtlasLine_openImmersionIso i (rfl : i ≫ (f ≫ p) = _) G H
private abbrev commonAffineMap := actualCommonOpenAffineComparison f i k (EF f i F H) (EG f i G H)

private abbrev RF := (Scheme.Modules.pullbackCongr hA).app (MF F) ≪≫
  actualCanonicalModuleAtlasLine_affineFrameTensorIso F x a ha
private abbrev RG := (Scheme.Modules.pullbackCongr hB).app (MG f G) ≪≫
  actualCanonicalModuleAtlasLine_affineFrameTensorIso G y b hb

private theorem affinePullbackAdjoint_transport
    {A : CommRingCat.{0}} {Z : Scheme.{0}} {u v : Spec A ⟶ Z} (h : u = v)
    {M : Z.Modules} {N : (Spec A).Modules} (E : (Scheme.Modules.pullback v).obj M ≅ N)
    {V : Z.Opens} (e : u ⁻¹ᵁ V = ⊤) (t : Γ(M, V)) :
    affinePushforwardAdjointTop u ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv M N
      (((Scheme.Modules.pullbackCongr h).app M) ≪≫ E).hom) e t =
    affinePushforwardAdjointTop v
      ((Scheme.Modules.pullbackPushforwardAdjunction v).homEquiv M N E.hom) (h ▸ e) t := by
  subst v
  change affinePushforwardAdjointTop u
    ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv M N ((𝟙 _) ≫ E.hom)) e t = _
  rw [Category.id_comp]

private theorem affineTargetSectionMap_comp
    {A : CommRingCat.{0}} {X Y : Scheme.{0}} (f : Y ⟶ X) (v : Spec A ⟶ Y)
    {U : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (e : (v ≫ f) ⁻¹ᵁ U = ⊤) :
    affineTargetSectionMap (v ≫ f) e = f.app U ≫ affineTargetSectionMap v (U := f ⁻¹ᵁ U) e := by
  let ρ := f.app U ≫ affineTargetSectionMap v (U := f ⁻¹ᵁ U) e
  have hρ : Spec.map ρ ≫ hU.fromSpec = v ≫ f := by
    dsimp only [ρ]
    rw [Spec.map_comp, Category.assoc, ← f.appLE_eq_app,
      hU.SpecMap_appLE_fromSpec f hV le_rfl, ← Category.assoc,
      specMap_affineTargetSectionMap v (U := f ⁻¹ᵁ U) e hV]
  exact (affineTargetSectionMap_eq_preimage (v ≫ f) e hU (Spec.map ρ) hρ).trans
    (Spec.preimage_map ρ)

private theorem affineTargetSectionMap_transport_value
    {A : CommRingCat.{0}} {Z : Scheme.{0}} {u v : Spec A ⟶ Z} (h : u = v)
    {V : Z.Opens} (e : u ⁻¹ᵁ V = ⊤) (t : Γ(Z, V)) :
    affineTargetSectionMap v (h ▸ e) t = affineTargetSectionMap u e t := by
  subst v
  rfl

private theorem affinePushforwardAdjointTop_transport_value
    {A : CommRingCat.{0}} {Z : Scheme.{0}} {u : Spec A ⟶ Z}
    {M : Z.Modules} {P : (Spec A).Modules} (g : (Scheme.Modules.pullback u).obj M ⟶ P)
    {V : Z.Opens} (e : u ⁻¹ᵁ V = ⊤) (t : Γ(M, V)) :
    let ad := Scheme.Modules.pullbackPushforwardAdjunction u
    g.app ⊤ (affinePushforwardAdjointTop u (ad.homEquiv M _ (𝟙 _)) e t) =
      affinePushforwardAdjointTop u (ad.homEquiv M P g) e t := by
  intro ad
  have hh : ad.homEquiv M P g =
      ad.homEquiv M _ (𝟙 _) ≫ (Scheme.Modules.pushforward u).map g := by
    rw [← Adjunction.homEquiv_naturality_right, Category.id_comp]
  rw [hh]
  exact (affinePushforwardAdjointTop_postcompose u _ _ e t).symm

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4500000 in
-- Detect the actual sheaf morphism by the original derivatives in the two affine frames.
/-- Over a genuine affine refinement of a common canonical open,
the whole canonical comparison is the tilde of the original extended
coefficient comparison. -/
theorem actualCanonicalAtlas_commonOpenAffineComparison_fundamental
    [Algebra.Etale (F x).ring T] [Algebra.Etale (G y).ring T]
    (hGroundA : let := (F x).ground; IsScalarTower K (F x).ring T)
    (hGroundB : let := (G y).ground; IsScalarTower K (G y).ring T)
    {U : X.Opens} {s : S}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (hW : IsAffineOpen ((i ≫ f) ⁻¹ᵁ U))
    (hx : U ≤ (F x).originalOpen) (hy : f ⁻¹ᵁ U ≤ (G y).originalOpen)
    (hxS : U ≤ ((H s).pushOpen (i ≫ f) (Category.assoc i f p)).originalOpen)
    (hyS : f ⁻¹ᵁ U ≤ ((H s).pushOpen i (rfl : i ≫ (f ≫ p) = _)).originalOpen)
    (e : (qF f i k) ⁻¹ᵁ U = ⊤) :
    let := (F x).ground
    let := (G y).ground
    let := hGroundA
    let := hGroundB
    (RF f i F x k a ha hA).inv ≫ (commonAffineMap f i F G H k).hom ≫ (RG f i G y k b hb hB).hom =
      (tilde.functor (CommRingCat.of T)).map
        (((F x).line.extensionCompare (T := T) (G y).line).val.toModuleIso.hom) := by
  let := (F x).ground
  let := (G y).ground
  let := hGroundA
  let := hGroundB
  let L := (F x).line
  let M := (G y).line
  let A := (F x).ring
  let B := (G y).ring
  let T₀ := CommRingCat.of T
  let P := ModuleCat.of T (T ⊗[A] L.coefficientModule)
  let Q := ModuleCat.of T (T ⊗[B] M.coefficientModule)
  let D₀ := commonAffineMap f i F G H k
  let R₁ := RF f i F x k a ha hA
  let R₂ := RG f i G y k b hb hB
  let E := (L.extensionCompare (T := T) M).val
  let E₀ := E.toModuleIso.hom
  let Φ := (tilde.functor T₀).map E₀
  let q₁ := qF f i k
  let q₂ := qG i k
  let ad₁ := Scheme.Modules.pullbackPushforwardAdjunction q₁
  let ad₂ := Scheme.Modules.pullbackPushforwardAdjunction q₂
  have e₂ : q₂ ⁻¹ᵁ f ⁻¹ᵁ U = ⊤ := e
  change R₁.inv ≫ D₀.hom ≫ R₂.hom = Φ
  apply actualAffineCanonicalAssociatedMaps_eq_of_fundamental L
    (extensionFrame (T := T) (G y).frame)
  intro z
  let hO := (F x).originalOpen_isAffine
  let j := (F x).fromAffineOpen hO le_rfl
  let c := X.presheaf.map (homOfLE hx).op ((Spec.preimage j) z)
  let t := actualCanonicalModuleAtlasLine_affineDerivative F hU hx c
  let t' := actualCanonicalModuleAtlasLine_affineDerivative G hV hy (f.app U c)
  let X₀ := affinePushforwardAdjointTop q₁ (ad₁.homEquiv (MF F) _ (𝟙 _)) e t
  let Y₀ := affinePushforwardAdjointTop q₂ (ad₂.homEquiv (MG f G) _ (𝟙 _)) e₂ t'
  let d : P := (1 : T) ⊗ₜ[A] L.fundamental (D K A z)
  let w := (tilde.isoTop (R := T₀) P).hom d
  let e' := D K T (affineTargetSectionMap q₂ e₂ (f.app U c))
  have hC : D₀.hom.app ⊤ X₀ = Y₀ :=
    actualCommonOpenAffineComparison_preserves_adjointTop f i k
      (EF f i F H) (EG f i G H) e t t'
      (actualCanonicalAtlas_openComparison_adjoint_affineDerivative f i F G H
        hU hV hW hx hy hxS hyS c)
  have eA : (Spec.map a ≫ (F x).toOriginal) ⁻¹ᵁ U = ⊤ := by
    rw [← hA]
    exact e
  have h₁ : R₁.hom.app ⊤ X₀ = w := by
    rw [affinePushforwardAdjointTop_transport_value]
    rw [affinePullbackAdjoint_transport hA]
    exact actualCanonicalModuleAtlasLine_affineFrameTensorIso_adjoint_originalDerivative
      F x a ha hU hx eA z
  let : IsOpenImmersion (Spec.map b ≫ (G y).toOriginal) :=
    hB ▸ inferInstanceAs (IsOpenImmersion (k ≫ i))
  have eB : (Spec.map b ≫ (G y).toOriginal) ⁻¹ᵁ (f ⁻¹ᵁ U) = ⊤ := by
    rw [← hB]
    exact e₂
  have h₂ : R₂.hom.app ⊤ Y₀ =
      (tilde.isoTop (R := T₀) Q).hom (M.extensionFundamental (T := T) e') := by
    rw [affinePushforwardAdjointTop_transport_value]
    rw [affinePullbackAdjoint_transport hB]
    have h := actualCanonicalModuleAtlasLine_affineFrameTensorIso_adjoint_affineDerivative
      G y b hb hGroundB hV hy eB (f.app U c)
    rw [affineTargetSectionMap_transport_value hB e₂] at h
    exact h
  have hα : affineTargetSectionMap q₁ e c = algebraMap A T z := by
    let r := X.presheaf.map (homOfLE hx).op
    let β := affineTargetSectionMap q₁ e
    have hβ : Spec.map (Spec.preimage j ≫ r ≫ β) = Spec.map a := by
      apply (cancel_mono (F x).toOriginal).1
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Category.assoc, Category.assoc,
        (F x).fromAffineOpen_comp hO le_rfl, hO.map_fromSpec hU (homOfLE hx).op,
        specMap_affineTargetSectionMap q₁ e hU]
      exact hA
    have hh := ConcreteCategory.congr_hom (Spec.map_injective hβ) z
    exact hh.trans (DFunLike.congr_fun ha z)
  have hD : L.extensionFundamental (T := T) e' = d := by
    have hRing := ConcreteCategory.congr_hom (affineTargetSectionMap_comp f q₂ hU hV e) c
    change affineTargetSectionMap q₁ e c = affineTargetSectionMap q₂ e₂ (f.app U c) at hRing
    change L.extensionFundamental (T := T) (D K T (affineTargetSectionMap q₂ e₂ (f.app U c))) = d
    rw [← hRing, hα]
    change (AlgebraTensorModule.lTensor T T L.fundamental)
      ((tensorKaehlerEquivOfFormallyEtale K A T).symm (D K T (algebraMap A T z))) = _
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.lTensor_tmul]
  change (R₁.inv ≫ D₀.hom ≫ R₂.hom).app ⊤ w = Φ.app ⊤ w
  have hInv : R₁.inv.app ⊤ w = X₀ := by
    rw [← h₁, ← schemeHom_comp_apply, Iso.hom_inv_id]
    rfl
  rw [schemeHom_comp_apply, schemeHom_comp_apply, hInv, hC, h₂]
  have hE : E (L.extensionFundamental (T := T) e') = M.extensionFundamental (T := T) e' :=
    DFunLike.congr_fun (L.extensionCompare (T := T) M).property e'
  rw [hD] at hE
  rw [← hE]
  exact (ConcreteCategory.congr_hom (tilde.toOpen_map_app (R := T₀) (M := P) (N := Q) E₀ ⊤) d).symm

end WP.AlgebraicGeometry.MarkedCurves
