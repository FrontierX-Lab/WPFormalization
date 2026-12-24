import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianFilteredEtaleModel
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOverlapIsoDescent
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian

/-! Étaleness of the original scalar extension descends on the same
finitely presented affine morphism over Noetherian coefficient stages. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem affineGround_comp_constantsSpec {R : Type} [CommRing R]
    {X : Scheme.{0}} [IsAffine X] (r : X ⟶ Spec (CommRingCat.of R)) :
    X.isoSpec.hom ≫ Spec.map (constants r) = r := by
  rw [constants, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
    Category.assoc]
  change r ≫ (Spec (CommRingCat.of R)).toSpecΓ ≫
    Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv = r
  rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private theorem affineChart_scalarModel {B C R : Type} [CommRing B] [CommRing C] [CommRing R]
    [Algebra B R] [Algebra B C] {X : Scheme.{0}} [IsAffine X] (g : X ⟶ Spec (CommRingCat.of R))
    (θ : let _ : Algebra R Γ(X, ⊤) := groundAlgebra g; R ⊗[B] C ≃ₐ[R] Γ(X, ⊤)) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap B C))
    let y := Spec.map (CommRingCat.ofHom (algebraMap B R))
    ∃ e : X ≅ pullback y p, e.hom ≫ pullback.fst y p = g := by
  intro p y
  let _ : Algebra R Γ(X, ⊤) := groundAlgebra g
  let μ := pullbackSpecIso B R C
  let E := X.isoSpec ≪≫ Scheme.Spec.mapIso θ.toRingEquiv.toCommRingCatIso.op ≪≫ μ.symm
  refine ⟨E, ?_⟩
  change (X.isoSpec.hom ≫ Spec.map θ.toRingEquiv.toCommRingCatIso.hom ≫ μ.inv) ≫
    pullback.fst y p = g
  rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
  have hMap : CommRingCat.ofHom (algebraMap R (R ⊗[B] C)) ≫
      θ.toRingEquiv.toCommRingCatIso.hom = constants g := by
    exact CommRingCat.hom_ext (RingHom.ext θ.commutes)
  rw [hMap]
  exact affineGround_comp_constantsSpec g

variable {I : Type} [Category.{0} I] [IsCofiltered I]
  (D : I ⥤ CommRingCat.{0}ᵒᵖ) (c : Cocone D.leftOp) (hc : IsColimit c)

private abbrev F := D ⋙ Scheme.Spec
private abbrev cS := Scheme.Spec.mapCone (coneOfCoconeLeftOp c)
private abbrev q (i : I) := (cS D c).π.app i

private def refineIso {Y : Scheme.{0}} {i j : I} (u : j ⟶ i) (p : Y ⟶ (F D).obj i) :
    pullback (q D c j) (pullback.fst ((F D).map u) p) ≅ pullback (q D c i) p :=
  pullbackRightPullbackFstIso ((F D).map u) p (q D c j) ≪≫
    pullback.congrHom ((cS D c).w u) rfl

omit [IsCofiltered I] in
private theorem refineIso_fst {Y : Scheme.{0}} {i j : I}
    (u : j ⟶ i) (p : Y ⟶ (F D).obj i) :
    (refineIso D c u p).hom ≫ pullback.fst (q D c i) p =
      pullback.fst (q D c j) (pullback.fst ((F D).map u) p) := by
  let f := (F D).map u
  have H (s t : Spec c.pt ⟶ (F D).obj i) (h : s = t) :
      (pullback.congrHom h (rfl : p = p)).hom ≫ pullback.fst t p = pullback.fst s p := by
    subst t
    simp [pullback.congrHom]
  change ((pullbackRightPullbackFstIso f p (q D c j)).hom ≫
    (pullback.congrHom ((cS D c).w u) (rfl : p = p)).hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, H, pullbackRightPullbackFstIso_hom_fst]

include hc

set_option maxHeartbeats 1800000 in
-- The original comparison and both finite-stage comparisons use literal Cartesian squares.
/-- Étaleness of the actual original affine scalar extension is
witnessed by a later scalar extension of the already chosen morphism. -/
theorem exists_actualNoetherianFiniteStageEtaleRefinement [∀ i, IsNoetherianRing (D.leftOp.obj i)]
    {i : I} {Y : Scheme.{0}} (p : Y ⟶ (F D).obj i)
    [IsAffine Y] [LocallyOfFinitePresentation p]
    [Etale (pullback.fst (q D c i) p)] :
    ∃ (j : I) (u : j ⟶ i), Etale (pullback.fst ((F D).map u) p) := by
  let q₀ : pullback (q D c i) p ⟶ Spec c.pt := pullback.fst (q D c i) p
  let _ : IsAffine ((F D).obj i) := by
    change IsAffine (Spec (D.obj i).unop)
    infer_instance
  let _ : IsAffine (Spec c.pt) := inferInstance
  let _ : IsAffineHom p := inferInstance
  let _ : IsAffineHom q₀ := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom p)
  let _ : IsAffine (pullback (q D c i) p) := isAffine_of_isAffineHom q₀
  let _ : Algebra c.pt Γ(pullback (q D c i) p, ⊤) := groundAlgebra q₀
  have ha : Etale ((pullback (q D c i) p).isoSpec.hom ≫ Spec.map (constants q₀)) := by
    rw [affineGround_comp_constantsSpec]
    infer_instance
  let _ : Algebra.Etale c.pt Γ(pullback (q D c i) p, ⊤) :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
      ((MorphismProperty.cancel_left_of_respectsIso @Etale
        (pullback (q D c i) p).isoSpec.hom (Spec.map (constants q₀))).mp ha))
  obtain ⟨s, C, _, _, hEtale, ⟨e⟩⟩ :=
    exists_actualEtaleAlgebraModel_over_noetherianFilteredStages D.leftOp c hc
      (↥Γ(pullback (q D c i) p, ⊤))
  let _ : Algebra (D.leftOp.obj s) c.pt := (c.ι.app s).hom.toAlgebra
  let r := Spec.map (CommRingCat.ofHom (algebraMap (D.leftOp.obj s) C))
  let _ : Etale r := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr hEtale)
  obtain ⟨E, hE⟩ := affineChart_scalarModel q₀ e
  have hE₀ : E.hom ≫ pullback.fst (q D c s.unop) r = q₀ := hE
  let k := IsCofiltered.min i s.unop
  let u : k ⟶ i := IsCofiltered.minToLeft _ _
  let v : k ⟶ s.unop := IsCofiltered.minToRight _ _
  let p' := pullback.fst ((F D).map u) p
  let r' := pullback.fst ((F D).map v) r
  let Ep := refineIso D c u p
  let Er := refineIso D c v r
  let E' := Ep ≪≫ E ≪≫ Er.symm
  have hEp := refineIso_fst D c u p
  have hEr := refineIso_fst D c v r
  have hInv : Er.inv ≫ pullback.fst (q D c k) r' = pullback.fst (q D c s.unop) r :=
    (congrArg (Er.inv ≫ ·) hEr.symm).trans (Iso.inv_hom_id_assoc Er _)
  have hE' : E'.hom ≫ pullback.fst (q D c k) r' = pullback.fst (q D c k) p' := by
    simp only [E', Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [hInv, hE₀]
    exact hEp
  let D' := Over.forget k ⋙ F D
  let t' : D' ⟶ (Functor.const (Over k)).obj ((F D).obj k) := {
    app a := (F D).map a.hom
    naturality a b w := by
      change (F D).map w.left ≫ (F D).map b.hom = (F D).map a.hom ≫ 𝟙 _
      rw [← Functor.map_comp, Over.w, Category.comp_id] }
  let c' := (cS D c).whisker (Over.forget k)
  have hcS : IsLimit (cS D c) :=
    isLimitOfPreserves _ (isLimitConeOfCoconeLeftOp _ hc)
  have hc' : IsLimit c' :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget k) (cS D c)).symm hcS
  have hq' (a : Over k) : c'.π.app a ≫ t'.app a = q D c k := (cS D c).w a.hom
  have _ {a b : Over k} (w : a ⟶ b) : IsAffineHom (D'.map w) := by
    change IsAffineHom (Spec.map (D.map w.left).unop)
    infer_instance
  let _ (a : Over k) : CompactSpace ↥(D'.obj a) := by
    change CompactSpace ↥(Spec (D.obj a.left).unop)
    infer_instance
  let _ (a : Over k) : QuasiSeparatedSpace ↥(D'.obj a) := by
    change QuasiSeparatedSpace ↥(Spec (D.obj a.left).unop)
    infer_instance
  let _ : IsAffineHom r := inferInstance
  let _ : QuasiCompact p' := MorphismProperty.pullback_fst _ _ (inferInstance : QuasiCompact p)
  let _ : QuasiSeparated p' := MorphismProperty.pullback_fst _ _ (inferInstance : QuasiSeparated p)
  let _ : LocallyOfFinitePresentation p' :=
    MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFinitePresentation p)
  let _ : QuasiCompact r' := MorphismProperty.pullback_fst _ _ (inferInstance : QuasiCompact r)
  let _ : QuasiSeparated r' := MorphismProperty.pullback_fst _ _ (inferInstance : QuasiSeparated r)
  let _ : Etale r' := MorphismProperty.pullback_fst _ _ (inferInstance : Etale r)
  obtain ⟨b, M, hM, _⟩ := exists_actualBaseChangedOverlapIso_at_finiteStage
    D' t' p' r' c' (q D c k) hq' hc' E' hE'
  let f := t'.app b
  have hEt : Etale (pullback.fst f p') := by rw [← hM]; infer_instance
  refine ⟨b.left, b.hom ≫ u, ?_⟩
  have hMap : (F D).map (b.hom ≫ u) = f ≫ (F D).map u := (F D).map_comp _ _
  let P := pullbackRightPullbackFstIso ((F D).map u) p f ≪≫ pullback.congrHom hMap.symm rfl
  apply (MorphismProperty.cancel_left_of_respectsIso @Etale P.hom _).mp
  have hProj : P.hom ≫ pullback.fst ((F D).map (b.hom ≫ u)) p = pullback.fst f p' := by
    simp [P, pullback.congrHom, p']
  rwa [hProj]

omit [IsCofiltered I] hc in
private theorem etale_pullback_iff_iso_bases {A A' S S' X : Scheme.{0}}
    (f : A ⟶ S) (f' : A' ⟶ S') (p : X ⟶ S)
    (eA : A ≅ A') (eS : S ≅ S') (h : eA.hom ≫ f' = f ≫ eS.hom) :
    Etale (pullback.fst f p) ↔ Etale (pullback.fst f' (p ≫ eS.hom)) := by
  let E := asIso (pullback.map f p f' (p ≫ eS.hom) eA.hom (𝟙 _) eS.hom
    h.symm (by simp only [Category.id_comp]))
  exact MorphismProperty.arrow_mk_iso_iff @Etale
    (Arrow.isoMk E eA (by simp [E, pullback.map]))

omit hc in
set_option maxHeartbeats 1100000 in
-- Translating the affine stages through Spec and global sections retains the actual maps.
/-- The same-affine-map étale refinement applies to a diagram presented
as affine Noetherian schemes with their actual affine transitions. -/
theorem exists_actualAffineNoetherianFiniteStageEtaleRefinement
    (G : I ⥤ Scheme.{0}) (d : Cone G) (hd : IsLimit d)
    [∀ i, IsAffine (G.obj i)] [∀ i, IsLocallyNoetherian (G.obj i)]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (G.map u)]
    {i : I} {Y : Scheme.{0}} (p : Y ⟶ G.obj i) [IsAffine Y] [LocallyOfFinitePresentation p]
    [Etale (pullback.fst (d.π.app i) p)] :
    ∃ (j : I) (u : j ⟶ i), Etale (pullback.fst (G.map u) p) := by
  let A := G ⋙ Scheme.Γ.rightOp
  let a : Cocone A.leftOp := Scheme.Γ.mapCocone d.op
  have ha : IsColimit a := (nonempty_isColimit_Γ_mapCocone G d hd).some
  have _ (j : Iᵒᵖ) : IsNoetherianRing (A.leftOp.obj j) := by
    change IsNoetherianRing Γ(G.obj j.unop, ⊤)
    exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let _ : IsAffine d.pt := Scheme.isAffine_of_isLimit d hd
  let f : d.pt ⟶ G.obj i := d.π.app i
  let p' := p ≫ (G.obj i).isoSpec.hom
  let _ : LocallyOfFinitePresentation p' := inferInstance
  let _ : Etale (pullback.fst (q A a i) p') :=
    (etale_pullback_iff_iso_bases f (q A a i) p d.pt.isoSpec (G.obj i).isoSpec
      (Scheme.isoSpec_hom_naturality f)).mp inferInstance
  obtain ⟨j, u, hu⟩ := exists_actualNoetherianFiniteStageEtaleRefinement A a ha p'
  refine ⟨j, u, ?_⟩
  exact (etale_pullback_iff_iso_bases (G.map u) ((F A).map u) p
    (G.obj j).isoSpec (G.obj i).isoSpec (Scheme.isoSpec_hom_naturality (G.map u))).mpr hu

end WP.AlgebraicGeometry.MarkedCurves
