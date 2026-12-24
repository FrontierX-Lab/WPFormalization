import Papers.WP.Proof.External.Classical.ActualIntegralCurveSectionMono

/-! A section on the first curve produces a monomorphism into its mixed twist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

variable {Y X : Scheme.{0}} {A B C : X.Modules}

/-- Existence of an honest monomorphism of modules on the same scheme. -/
def ModuleEmbedding (A B : X.Modules) : Prop := ∃ f : A ⟶ B, Mono f

theorem ModuleEmbedding.ofIso (e : A ≅ B) : ModuleEmbedding A B :=
  ⟨e.hom, inferInstance⟩

theorem ModuleEmbedding.trans (h : ModuleEmbedding A B) (k : ModuleEmbedding B C) :
    ModuleEmbedding A C := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨f ≫ g, inferInstance⟩

theorem ModuleEmbedding.twist (h : ModuleEmbedding A B) (L : X.Modules)
    {ι : Type} (O : ι → X.Opens) (ho : iSup O = ⊤)
    (e : ∀ j, L.over (O j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O j))) :
    ModuleEmbedding (lineTwist L A) (lineTwist L B) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨d, _, _, hd⟩ :=
    (restriction_of_mono f).twist (lineDual L) O ho (lineDualFrame L O e)
  exact ⟨d, hd.mono_f⟩

variable {K : Type} [Field K] {q : X ⟶ Spec (CommRingCat.of K)}

theorem ModuleEmbedding.rank (h : ModuleEmbedding A B) (hb : CurveFinite q B) :
    Module.finrank K (actualNativeAffineModuleCohomology q A 0) ≤
      Module.finrank K (actualNativeAffineModuleCohomology q B 0) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨d, g, w, hd⟩ := restriction_of_mono f
  let _ := hb.fin₀
  exact LinearMap.finrank_le_finrank_of_injective
    (nativeMap_injective q (ShortComplex.mk d g w) hd)

variable [IsIntegral Y] [IsNoetherian Y] (a : Y ⟶ X) (q : X ⟶ Spec (CommRingCat.of K))

/-- Global sections of the actual direct image already are sections on the curve. -/
theorem embedding_of_direct_image_section (N : Y.Modules) {ι : Type} (W : ι → Y.Opens)
    (hw : iSup W = ⊤)
    (e : ∀ j, N.over (W j) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (W j)))
    {M : X.Modules} (d : M ≅ (Scheme.Modules.pushforward a).obj N)
    (hn : Nontrivial (actualNativeAffineModuleCohomology q M 0)) :
    ModuleEmbedding (cutModule a) M := by
  let _ := structureHasExt X
  let D := SheafOfModules.toSheaf X.ringCatSheaf
  let E : actualNativeAffineModuleCohomology q M 0 ≃ (unit Y ⟶ N) :=
    (Sheaf.H.equiv₀ (D.obj M) isTerminalTop).toEquiv.trans
      ((Equiv.ofBijective _
        (ConcreteCategory.bijective_of_isIso ((D.mapIso d).hom.hom.app (op ⊤)))).trans
        (actualGlobalUnitSectionEquiv N).symm)
  let _ : Nontrivial (unit Y ⟶ N) := E.injective.nontrivial
  obtain ⟨s, hs⟩ := exists_ne (0 : unit Y ⟶ N)
  let _ := integral_section_mono N W hw e s hs
  let _ : PreservesLimitsOfSize.{0, 0} (Scheme.Modules.pushforward a) :=
    (Scheme.Modules.pullbackPushforwardAdjunction a).rightAdjoint_preservesLimits
  exact ⟨(Scheme.Modules.pushforward a).map s ≫ d.inv, inferInstance⟩

/-- Both twists are handled on the curve by the genuine projection formula.
No point cokernel identification is needed. -/
theorem embedding_of_double_hom_section (L D : X.Modules) {ι κ : Type}
    (O : ι → X.Opens) (P : κ → X.Opens) (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (G : ∀ j, D.over (P j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (P j)))
    (hn : Nontrivial (actualNativeAffineModuleCohomology q
      (homSheaf X L (homSheaf X D (cutModule a))) 0)) :
    ModuleEmbedding (cutModule a) (homSheaf X L (homSheaf X D (cutModule a))) := by
  obtain ⟨W, hw, ⟨e⟩⟩ := doubleHomCut_frames a L D O P hO hP F G
  exact embedding_of_direct_image_section a q _ W hw e (doubleHomCutIso a L D O P hO hP F G) hn

end WP.NefFoundations.NativeCuts
