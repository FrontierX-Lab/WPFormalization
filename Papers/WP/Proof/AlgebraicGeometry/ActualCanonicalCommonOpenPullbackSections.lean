import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePushforwardAdjointSections
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameAdjoint

/-! Actual pullback of a common-open comparison on its original
compatible pair of local sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Postcomposing an affine pushforward adjunct acts on its top section
by the genuine affine module map. -/
theorem affinePushforwardAdjointTop_postcompose
    {T : CommRingCat.{0}} {X : Scheme.{0}} (v : Spec T ⟶ X)
    {M : X.Modules} {N Q : (Spec T).Modules}
    (t : M ⟶ (Scheme.Modules.pushforward v).obj N) (k : N ⟶ Q)
    {U : X.Opens} (e : v ⁻¹ᵁ U = ⊤) (x : Γ(M, U)) :
    affinePushforwardAdjointTop v (t ≫ (Scheme.Modules.pushforward v).map k) e x =
      k.app ⊤ (affinePushforwardAdjointTop v t e x) := by
  let z : Γ(N, v ⁻¹ᵁ U) := t.app U x
  let r := (eqToHom e.symm).op
  have hn := ConcreteCategory.congr_hom
    (((Scheme.Modules.toPresheaf (Spec T)).map k).naturality r) z
  change k.app ⊤ (N.presheaf.map r z) = Q.presheaf.map r (k.app (v ⁻¹ᵁ U) z) at hn
  rw [affinePushforwardAdjointTop, affinePushforwardAdjointTop, schemeHom_comp_apply,
    Scheme.Modules.pushforward_map_app]
  exact hn.symm

set_option maxHeartbeats 1450000 in
-- Read the strict composite of the two genuine inverse-image adjunctions.
private theorem actualModulePullbackAdjoint_map_app
    {U V W : Scheme.{0}} (f : U ⟶ V) (g : V ⟶ W)
    {M : W.Modules} {N : V.Modules}
    (a : (Scheme.Modules.pullback g).obj M ⟶ N) (E : W.Opens) (x : Γ(M, E)) :
    let L := (Scheme.Modules.pullback f).obj N
    let d := (Scheme.Modules.pullbackComp f g).inv.app M ≫ (Scheme.Modules.pullback f).map a
    let s := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M N a
    let t := (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv N L (𝟙 L)
    ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv M L d).app E x =
      t.app (g ⁻¹ᵁ E) (s.app E x) := by
  intro L d s t
  have hd : d = (Scheme.Modules.pullbackComp f g).inv.app M ≫
      (Scheme.Modules.pullback f).map a ≫ 𝟙 L := by
    rw [Category.comp_id]
  rw [hd, actualModulePullbackAdjoint_comp f g, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Category.assoc]
  change (s ≫ (Scheme.Modules.pushforward g).map t ≫
    (Scheme.Modules.pushforwardComp f g).hom.app L).app E x = _
  simp only [schemeHom_comp_apply, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app]
  rfl

section

variable {T : CommRingCat.{0}} {X Y S : Scheme.{0}}
  (f : Y ⟶ X) (i : S ⟶ Y) (k : Spec T ⟶ S)
  {MF : X.Modules} {MG : Y.Modules} {MH : S.Modules}
  (EF : (Scheme.Modules.pullback (i ≫ f)).obj MF ≅ MH)
  (EG : (Scheme.Modules.pullback i).obj MG ≅ MH)

private abbrev qF := k ≫ (i ≫ f)
private abbrev qG := k ≫ i
private abbrev AF := (Scheme.Modules.pullback (qF f i k)).obj MF
private abbrev AG := (Scheme.Modules.pullback (qG i k)).obj MG
private abbrev AW := (Scheme.Modules.pullback k).obj MH

/-- Present the pulled-back common-open map on the two composite
morphisms from the actual affine scheme to the original schemes. -/
def actualCommonOpenAffineComparison : AF (MF := MF) f i k ≅ AG (MG := MG) i k :=
  ((Scheme.Modules.pullbackComp k (i ≫ f)).app MF).symm ≪≫
    (Scheme.Modules.pullback k).mapIso (EF ≪≫ EG.symm) ≪≫
    (Scheme.Modules.pullbackComp k i).app MG

set_option maxRecDepth 2400 in
set_option maxHeartbeats 2900000 in
-- Paste the real pullback adjunctions and cancel the common target iso after comparison.
/-- The genuine common-open map on the affine pullback carries the
adjoint section on the source to the adjoint section on the target
whenever the original open adjunctions give the same section. -/
theorem actualCommonOpenAffineComparison_preserves_adjointTop
    {U : X.Opens} (e : (qF f i k) ⁻¹ᵁ U = ⊤) (x : Γ(MF, U)) (y : Γ(MG, f ⁻¹ᵁ U))
    (h : (((Scheme.Modules.pullbackPushforwardAdjunction (i ≫ f)).homEquiv MF MH EF.hom).app U) x =
      (show Γ(MH, (i ≫ f) ⁻¹ᵁ U) from
        (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv MG MH EG.hom).app (f ⁻¹ᵁ U)) y)) :
    let adjF := Scheme.Modules.pullbackPushforwardAdjunction (qF f i k)
    let adjG := Scheme.Modules.pullbackPushforwardAdjunction (qG i k)
    let x₀ := affinePushforwardAdjointTop (qF f i k) (adjF.homEquiv MF (AF f i k) (𝟙 _)) e x
    let y₀ := affinePushforwardAdjointTop (qG i k) (U := f ⁻¹ᵁ U) (adjG.homEquiv MG (AG i k) (𝟙 _)) e y
    (actualCommonOpenAffineComparison f i k EF EG).hom.app ⊤ x₀ = y₀ := by
  let QF := qF f i k
  let QG := qG i k
  let L := AW (MH := MH) k
  let s := (Scheme.Modules.pullback k).mapIso EF
  let t := (Scheme.Modules.pullback k).mapIso EG
  let dF := ((Scheme.Modules.pullbackComp k (i ≫ f)).app MF).symm ≪≫ s
  let dG := ((Scheme.Modules.pullbackComp k i).app MG).symm ≪≫ t
  let α := Scheme.Modules.pullbackPushforwardAdjunction QF
  let β := Scheme.Modules.pullbackPushforwardAdjunction QG
  let x₀ := affinePushforwardAdjointTop QF (α.homEquiv MF (AF f i k) (𝟙 _)) e x
  let y₀ := affinePushforwardAdjointTop QG (U := f ⁻¹ᵁ U) (β.homEquiv MG (AG i k) (𝟙 _)) e y
  have ho : (actualCommonOpenAffineComparison f i k EF EG).hom ≫ dG.hom = dF.hom := by
    change (((Scheme.Modules.pullbackComp k (i ≫ f)).app MF).inv ≫
      (Scheme.Modules.pullback k).map (EF.hom ≫ EG.inv) ≫
      ((Scheme.Modules.pullbackComp k i).app MG).hom) ≫ dG.hom = dF.hom
    simp only [dG, dF, s, t, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← (Scheme.Modules.pullback k).map_comp EG.inv EG.hom, EG.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have htF : affinePushforwardAdjointTop QF (α.homEquiv MF L dF.hom) e x = dF.hom.app ⊤ x₀ := by
    have hh : α.homEquiv MF L dF.hom =
        α.homEquiv MF (AF f i k) (𝟙 _) ≫ (Scheme.Modules.pushforward QF).map dF.hom := by
      rw [← Adjunction.homEquiv_naturality_right, Category.id_comp]
    rw [hh]
    exact affinePushforwardAdjointTop_postcompose QF _ _ e x
  have htG : affinePushforwardAdjointTop QG (U := f ⁻¹ᵁ U) (β.homEquiv MG L dG.hom) e y =
      dG.hom.app ⊤ y₀ := by
    have hh : β.homEquiv MG L dG.hom =
        β.homEquiv MG (AG i k) (𝟙 _) ≫ (Scheme.Modules.pushforward QG).map dG.hom := by
      rw [← Adjunction.homEquiv_naturality_right, Category.id_comp]
    rw [hh]
    exact affinePushforwardAdjointTop_postcompose QG _ _ (U := f ⁻¹ᵁ U) e y
  have ht : affinePushforwardAdjointTop QF (α.homEquiv MF L dF.hom) e x =
      affinePushforwardAdjointTop QG (U := f ⁻¹ᵁ U) (β.homEquiv MG L dG.hom) e y := by
    rw [affinePushforwardAdjointTop, affinePushforwardAdjointTop]
    change L.presheaf.map (eqToHom e.symm).op
      ((α.homEquiv MF L ((Scheme.Modules.pullbackComp k (i ≫ f)).inv.app MF ≫
        (Scheme.Modules.pullback k).map EF.hom)).app U x) =
      L.presheaf.map (eqToHom e.symm).op
      ((β.homEquiv MG L ((Scheme.Modules.pullbackComp k i).inv.app MG ≫
        (Scheme.Modules.pullback k).map EG.hom)).app (f ⁻¹ᵁ U) y)
    rw [actualModulePullbackAdjoint_map_app k (i ≫ f) EF.hom U x,
      actualModulePullbackAdjoint_map_app k i EG.hom (f ⁻¹ᵁ U) y]
    exact congrArg (fun z : Γ(MH, (i ≫ f) ⁻¹ᵁ U) ↦ L.presheaf.map (eqToHom e.symm).op
      (((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv MH L (𝟙 L)).app _ z)) h
  change (actualCommonOpenAffineComparison f i k EF EG).hom.app ⊤ x₀ = y₀
  apply (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.toPresheaf (Spec T) ⋙ (evaluation _ _).obj (op ⊤)).map dG.hom)).injective
  change dG.hom.app ⊤ ((actualCommonOpenAffineComparison f i k EF EG).hom.app ⊤ x₀) = _
  rw [← schemeHom_comp_apply, ho, ← htF, ht, htG]
  rfl

end

end WP.AlgebraicGeometry.MarkedCurves
