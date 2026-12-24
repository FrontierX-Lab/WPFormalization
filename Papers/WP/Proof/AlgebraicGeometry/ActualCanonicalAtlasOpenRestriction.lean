import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasOpenImmersion

/-! The genuine canonical module on a relative open subscheme is the
restriction of the original relative canonical module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
  (f : Y ⟶ X) [IsOpenImmersion f] (hf : f ≫ p = q)
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)

private def jointFrames (i : X ⊕ Y) :
    ActualRelativeCanonicalModuleFrame p (Sum.elim id f i) :=
  match i with
  | .inl x => F x
  | .inr y => (G y).pushOpen f hf

private abbrev U (i : X ⊕ Y) := (jointFrames f hf F G i).originalOpen
private abbrev V (y : Y) := (G y).originalOpen

omit [X.IsSeparated] [Y.IsSeparated] in
private theorem fullCover : iSup (U f hf F G) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  exact Opens.mem_iSup.mpr ⟨Sum.inl x, (F x).originalOpen_mem⟩

omit [X.IsSeparated] [Y.IsSeparated] in
private theorem frameCover : iSup (fun y : Y ↦ f ⁻¹ᵁ U f hf F G (Sum.inr y)) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  refine Opens.mem_iSup.mpr ⟨y, ?_⟩
  exact ((G y).pushOpen_originalOpen f hf).symm ▸ (G y).originalOpen_mem

set_option maxHeartbeats 1000000 in
-- The true frames are compared on their literal affine overlap in the original open subscheme.
private theorem frameOverlap (y z : Y) :
    let hOpen (y : Y) : f ⁻¹ᵁ U f hf F G (Sum.inr y) = V G y :=
      (G y).pushOpen_originalOpen f hf
    (Y.presheaf.map (homOfLE (inf_le_inf (hOpen y).ge (hOpen z).ge)).op)
      (actualZariskiGluedLine_restrictTransition (U f hf F G)
        (actualCanonicalModuleIndexedTransition (jointFrames f hf F G)) f (Sum.inr y) (Sum.inr z)) =
      actualCanonicalModuleIndexedTransition G y z := by
  intro hOpen
  let UY := U f hf F G (Sum.inr y)
  let UZ := U f hf F G (Sum.inr z)
  let W := UY ⊓ UZ
  let B := V G y ⊓ V G z
  have hW : IsAffineOpen W :=
    ((G y).pushOpen f hf).originalOpen_isAffine.inf ((G z).pushOpen f hf).originalOpen_isAffine
  have hB : IsAffineOpen B := (G y).originalOpen_isAffine.inf (G z).originalOpen_isAffine
  have hEq : f ⁻¹ᵁ W = B := congrArg₂ (· ⊓ ·) (hOpen y) (hOpen z)
  have hBW : IsAffineOpen (f ⁻¹ᵁ W) := hEq.symm ▸ hB
  have hRange : W ≤ f.opensRange := by
    refine inf_le_left.trans ?_
    change ((G y).toOriginal ≫ f).opensRange ≤ f.opensRange
    rw [Scheme.Hom.opensRange_comp]
    exact f.image_le_opensRange _
  have hz : f ⁻¹ᵁ W ≤ (G z).originalOpen := hEq.le.trans inf_le_right
  have hy : f ⁻¹ᵁ W ≤ (G y).originalOpen := hEq.le.trans inf_le_left
  have h := (G z).pushOpen_transition f hf (G y) hW hBW inf_le_right inf_le_left hz hy hRange
  change (Y.presheaf.map (homOfLE hEq.ge).op)
    (f.app W (actualCanonicalModuleIndexedTransition
      (jointFrames f hf F G) (Sum.inr y) (Sum.inr z))) = _
  change f.app W (actualCanonicalModuleIndexedTransition
    (jointFrames f hf F G) (Sum.inr y) (Sum.inr z)) =
    ((G z).transition (G y) hBW hz hy).val at h
  rw [h]
  exact (G z).transition_restrict (G y) hBW hB hz hy hEq.ge

set_option maxHeartbeats 1150000 in
-- The joint source atlas computes the genuine inverse image from its pushed open frame subfamily.
/-- The original relative canonical atlas pulls back along an actual
open immersion to any actual canonical atlas on the open subscheme. -/
def actualCanonicalModuleAtlasLine_openImmersionIso :
    (Scheme.Modules.pullback f).obj (actualCanonicalModuleAtlasLine F) ≅
      actualCanonicalModuleAtlasLine G := by
  let J := jointFrames f hf F G
  let E : actualCanonicalModuleAtlasLine F ≅ actualCanonicalModuleIndexedLine J :=
    actualCanonicalModuleIndexedLine_choiceIso F J
      (by
        apply eq_top_iff.mpr
        intro x _
        exact Opens.mem_iSup.mpr ⟨x, (F x).originalOpen_mem⟩) (fullCover f hf F G)
  exact (Scheme.Modules.pullback f).mapIso E ≪≫
    actualCanonicalModuleIndexedLine_pullback_subcoverIso J f (fullCover f hf F G) Sum.inr
      (frameCover f hf F G) ≪≫
    actualZariskiGluedLine_congr (fun y : Y ↦ f ⁻¹ᵁ U f hf F G (Sum.inr y))
      (fun y z ↦ actualZariskiGluedLine_restrictTransition (U f hf F G)
        (actualCanonicalModuleIndexedTransition J) f (Sum.inr y) (Sum.inr z))
      (actualCanonicalModuleIndexedTransition G) (fun y ↦ (G y).pushOpen_originalOpen f hf)
      (frameOverlap f hf F G)

set_option maxHeartbeats 1400000 in
-- The inverse-image adjunction, atlas change, and chart selection all retain the exact coefficients.
/-- The adjoint of the actual open-immersion comparison reads the
original cross-frame transition on any common actual open, followed
by the literal structure-sheaf restriction to the open subscheme. -/
theorem actualCanonicalModuleAtlasLine_openImmersionIso_adjoint_sectionFrame
    {V : X.Opens} {x : X} {y : Y} (hx : V ≤ (F x).originalOpen)
    (hy : V ≤ ((G y).pushOpen f hf).originalOpen)
    (t : Γ(actualCanonicalModuleAtlasLine F, V)) :
    actualCanonicalModuleAtlasLine_sectionFrame G
      ((f.preimage_mono hy).trans ((G y).pushOpen_originalOpen f hf).le)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        (actualCanonicalModuleAtlasLine_openImmersionIso f hf F G).hom).val.app (op V) t) =
      f.app V ((X.presheaf.map (homOfLE (le_inf hy hx)).op)
        (actualCanonicalModuleIndexedTransition (jointFrames f hf F G) (Sum.inr y) (Sum.inl x)) *
        actualCanonicalModuleAtlasLine_sectionFrame F hx t) := by
  let J := jointFrames f hf F G
  let hF : iSup (fun x => (F x).originalOpen) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (F x).originalOpen_mem⟩
  let E := actualCanonicalModuleIndexedLine_choiceIso F J hF (fullCover f hf F G)
  let C := actualCanonicalModuleIndexedLine_pullback_subcoverIso J f
    (fullCover f hf F G) Sum.inr (frameCover f hf F G)
  let hOpen := fun y => (G y).pushOpen_originalOpen f hf
  let D := actualZariskiGluedLine_congr _ _
      (actualCanonicalModuleIndexedTransition G) hOpen (frameOverlap f hf F G)
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  change actualCanonicalModuleIndexedLine_sectionFrame G
    ((f.preimage_mono hy).trans (hOpen y).le)
    ((a.homEquiv _ _ (((Scheme.Modules.pullback f).map E.hom ≫ C.hom) ≫ D.hom)).val.app
      (op V) t) = _
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left]
  let u := (a.homEquiv _ _ C.hom).val.app (op V) (E.hom.val.app (op V) t)
  change actualCanonicalModuleIndexedLine_sectionFrame G
    ((f.preimage_mono hy).trans (hOpen y).le) (D.hom.val.app (op (f ⁻¹ᵁ V)) u) = _
  rw [show actualCanonicalModuleIndexedLine_sectionFrame G
        ((f.preimage_mono hy).trans (hOpen y).le) (D.hom.val.app (op (f ⁻¹ᵁ V)) u) =
      actualCanonicalModuleIndexedLine_pullbackSubcoverSectionFrame J f Sum.inr
        (k := y) (f.preimage_mono hy) u from
    actualCanonicalModuleIndexedLine_pullbackSubcoverCongr_sectionFrame J G f Sum.inr
      hOpen (frameOverlap f hf F G) (f.preimage_mono hy) u]
  rw [show actualCanonicalModuleIndexedLine_pullbackSubcoverSectionFrame J f Sum.inr
      (k := y) (f.preimage_mono hy) u = f.app V
        (actualCanonicalModuleIndexedLine_sectionFrame J (i := Sum.inr y) hy
          (E.hom.val.app (op V) t)) from
    actualCanonicalModuleIndexedLine_pullback_subcoverAdjoint_sectionFrame J f
      (fullCover f hf F G) Sum.inr (frameCover f hf F G) (k := y) hy
      (E.hom.val.app (op V) t)]
  exact congrArg (f.app V)
    (actualCanonicalModuleIndexedLine_choiceIso_sectionFrame F J hF (fullCover f hf F G)
      (i := x) (k := Sum.inr y) hx hy t)

/-- On an actual common affine refinement, the fixed open comparison
uses the actual affine transition of the original and pushed frames. -/
theorem actualCanonicalModuleAtlasLine_openImmersionIso_adjoint_affineSectionFrame
    {V : X.Opens} {x : X} {y : Y} (hV : IsAffineOpen V)
    (hx : V ≤ (F x).originalOpen) (hy : V ≤ ((G y).pushOpen f hf).originalOpen)
    (t : Γ(actualCanonicalModuleAtlasLine F, V)) :
    actualCanonicalModuleAtlasLine_sectionFrame G
      ((f.preimage_mono hy).trans ((G y).pushOpen_originalOpen f hf).le)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        (actualCanonicalModuleAtlasLine_openImmersionIso f hf F G).hom).val.app (op V) t) =
      f.app V (((F x).transition ((G y).pushOpen f hf) hV hx hy).val *
        actualCanonicalModuleAtlasLine_sectionFrame F hx t) := by
  rw [actualCanonicalModuleAtlasLine_openImmersionIso_adjoint_sectionFrame f hf F G hx hy t]
  exact congrArg (fun a : Γ(X, V) =>
    f.app V (a * actualCanonicalModuleAtlasLine_sectionFrame F hx t))
    (actualCanonicalModuleIndexedTransition_restrict (jointFrames f hf F G)
      (Sum.inr y) (Sum.inl x) hV (le_inf hy hx))

end WP.AlgebraicGeometry.MarkedCurves
