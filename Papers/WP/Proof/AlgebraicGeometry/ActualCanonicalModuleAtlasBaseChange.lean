import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasAffineOverlapAssembly
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalOverlapScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAffineBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiGluedLineSubcoverNaturality

/-! Arbitrary scalar change of the actual relative canonical module atlas,
with the original and changed affine presentations compared on their true overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (L : ActualRelativeAffineCanonicalLine R A) (S : Type) [CommRing S] [Algebra R S]

/-- The exact scalar comparison of either affine presentation carries its
entire fundamental map. -/
theorem affineBaseChangeCoefficient_preservesFundamental :
    PreservesBaseChangedFundamental L (L.affineBaseChange S) (L.affineBaseChangeCoefficient S) :=
  preservesBaseChangedFundamental_of_derivatives fun a => by
    simpa only [one_smul] using L.affineBaseChangeCoefficient_fundamental S (1 : S ⊗[R] A) a

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open ActualRelativeCanonicalModuleFrame

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)}

private abbrev baseChangeMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private abbrev changedScheme := pullback p (baseChangeMap R S)
private abbrev originalProjection := pullback.fst p (baseChangeMap R S)
private abbrev changedGroundProjection := pullback.snd p (baseChangeMap R S)

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)

/-- The original affine canonical frames give actual affine
canonical frames on the scalar-extended total curve. -/
def actualCanonicalModuleFrame_baseChange (y : changedScheme (p := p) (S := S)) :
    ActualRelativeCanonicalModuleFrame (changedGroundProjection (p := p) (S := S)) y :=
  let frame := F (originalProjection (p := p) (S := S) y)
  letI := frame.ground
  frame.scalarChange (frame.line.affineBaseChange S) (frame.line.affineBaseChangeCoefficient S)

variable [X.IsSeparated]

private theorem changedSchemeSeparated : (changedScheme (p := p) (S := S)).IsSeparated := by
  constructor
  rw [← terminal.comp_from (changedGroundProjection (p := p) (S := S))]
  infer_instance

attribute [local instance] changedSchemeSeparated

private def scalarFrame {y : changedScheme (p := p) (S := S)}
    (frame : ActualRelativeCanonicalModuleFrame p (originalProjection (p := p) (S := S) y)) :
    ActualRelativeCanonicalModuleFrame (changedGroundProjection (p := p) (S := S)) y :=
  letI := frame.ground
  frame.scalarChange (frame.line.affineBaseChange S) (frame.line.affineBaseChangeCoefficient S)

omit [X.IsSeparated] in
private theorem scalarFrame_originalOpen {y : changedScheme (p := p) (S := S)}
    (frame : ActualRelativeCanonicalModuleFrame p (originalProjection (p := p) (S := S) y)) :
    (scalarFrame frame).originalOpen =
      originalProjection (p := p) (S := S) ⁻¹ᵁ frame.originalOpen := by
  let := frame.ground
  exact frame.scalarChange_originalOpen (frame.line.affineBaseChange S)
    (frame.line.affineBaseChangeCoefficient S)

omit [X.IsSeparated] in
private theorem scalarTransition_cross {y z : changedScheme (p := p) (S := S)}
    (F : ActualRelativeCanonicalModuleFrame p (originalProjection (p := p) (S := S) z))
    (G : ActualRelativeCanonicalModuleFrame p (originalProjection (p := p) (S := S) y))
    {W : X.Opens} (hW : IsAffineOpen W)
    (hV : IsAffineOpen (originalProjection (p := p) (S := S) ⁻¹ᵁ W))
    (i : W ≤ F.originalOpen) (j : W ≤ G.originalOpen)
    (i' : originalProjection (p := p) (S := S) ⁻¹ᵁ W ≤ (scalarFrame F).originalOpen)
    (j' : originalProjection (p := p) (S := S) ⁻¹ᵁ W ≤ (scalarFrame G).originalOpen) :
    (originalProjection (p := p) (S := S)).app W (F.transition G hW i j : Γ(X, W)) =
      ((scalarFrame F).transition (scalarFrame G) hV i' j' :
        Γ(changedScheme (p := p) (S := S), originalProjection (p := p) (S := S) ⁻¹ᵁ W)) := by
  let := F.ground
  let := G.ground
  obtain ⟨eF, hMF, hFF⟩ := scalarChange_overlapComparison hW F (F.line.affineBaseChange S)
    (F.line.affineBaseChangeCoefficient S) hV i i'
    (F.line.affineBaseChangeCoefficient_preservesFundamental S)
  obtain ⟨eG, hMG, hFG⟩ := scalarChange_overlapComparison hW G (G.line.affineBaseChange S)
    (G.line.affineBaseChangeCoefficient S) hV j j'
    (G.line.affineBaseChangeCoefficient_preservesFundamental S)
  exact transition_scalarChange (IsPullback.of_hasPullback p (baseChangeMap R S))
    hW hV F G (scalarFrame F) (scalarFrame G) i j i' j' eF eG hMF hMG hFF hFG

set_option maxHeartbeats 600000 in
-- The actual overlap preimage is rewritten using the two chart-open comparisons.
private theorem scalarFramePair_alignment {y z : changedScheme (p := p) (S := S)}
    (F : ActualRelativeCanonicalModuleFrame p (originalProjection (p := p) (S := S) z))
    (G : ActualRelativeCanonicalModuleFrame p (originalProjection (p := p) (S := S) y)) :
    let g := originalProjection (p := p) (S := S)
    let W := G.originalOpen ⊓ F.originalOpen
    let V := (scalarFrame G).originalOpen ⊓ (scalarFrame F).originalOpen
    let hW := G.originalOpen_isAffine.inf F.originalOpen_isAffine
    let hV := (scalarFrame G).originalOpen_isAffine.inf (scalarFrame F).originalOpen_isAffine
    let h : V ≤ g ⁻¹ᵁ W :=
      inf_le_inf (scalarFrame_originalOpen G).le (scalarFrame_originalOpen F).le
    ((changedScheme (p := p) (S := S)).presheaf.map (homOfLE h).op)
        (g.app W (F.transition G hW inf_le_right inf_le_left : Γ(X, W))) =
      ((scalarFrame F).transition (scalarFrame G) hV inf_le_right inf_le_left :
        Γ(changedScheme (p := p) (S := S), V)) := by
  intro g W V hW hV h
  have e : g ⁻¹ᵁ W = V :=
    congrArg₂ (· ⊓ ·) (scalarFrame_originalOpen G).symm (scalarFrame_originalOpen F).symm
  have hV' : IsAffineOpen (g ⁻¹ᵁ W) := e.symm ▸ hV
  have i' : g ⁻¹ᵁ W ≤ (scalarFrame F).originalOpen := e.le.trans inf_le_right
  have j' : g ⁻¹ᵁ W ≤ (scalarFrame G).originalOpen := e.le.trans inf_le_left
  have hScalar : g.app W (F.transition G hW inf_le_right inf_le_left : Γ(X, W)) =
      ((scalarFrame F).transition (scalarFrame G) hV' i' j' :
        Γ(changedScheme (p := p) (S := S), g ⁻¹ᵁ W)) :=
    scalarTransition_cross F G hW hV' inf_le_right inf_le_left i' j'
  rw [hScalar]
  exact (scalarFrame F).transition_restrict (scalarFrame G) hV' hV i' j' h

set_option maxHeartbeats 500000 in
-- The two actual affine overlaps carry the original and changed chart algebras.
private theorem scalarChangeTransition (y z : changedScheme (p := p) (S := S))
    (hV : IsAffineOpen (originalProjection (p := p) (S := S) ⁻¹ᵁ
      ((F (originalProjection (p := p) (S := S) y)).originalOpen ⊓
        (F (originalProjection (p := p) (S := S) z)).originalOpen))) :
    let g := originalProjection (p := p) (S := S)
    let W := (F (g y)).originalOpen ⊓ (F (g z)).originalOpen
    let G := actualCanonicalModuleFrame_baseChange (S := S) F
    let i : g ⁻¹ᵁ W ≤ (G y).originalOpen :=
      (g.preimage_mono inf_le_left).trans
        (scalarChange_originalOpen (F (g y)) _ _).ge
    let j : g ⁻¹ᵁ W ≤ (G z).originalOpen :=
      (g.preimage_mono inf_le_right).trans
        (scalarChange_originalOpen (F (g z)) _ _).ge
    g.app W (actualCanonicalModuleIndexedTransition F (g y) (g z)) =
      ((G z).transition (G y) hV j i : Γ(changedScheme (p := p) (S := S), g ⁻¹ᵁ W)) := by
  intro g W G i j
  let hW : IsAffineOpen W := (F (g y)).originalOpen_isAffine.inf (F (g z)).originalOpen_isAffine
  exact scalarTransition_cross (F (g z)) (F (g y)) hW hV inf_le_right inf_le_left j i

/-- Arbitrary affine base change of the actual original canonical line
agrees with the line glued from any actual frame atlas of the changed curve. -/
def actualCanonicalModuleAtlasLine_baseChangeIso
    (G : ∀ y : changedScheme (p := p) (S := S),
      ActualRelativeCanonicalModuleFrame (changedGroundProjection (p := p) (S := S)) y) :
    (Scheme.Modules.pullback (originalProjection (p := p) (S := S))).obj
        (actualCanonicalModuleAtlasLine F) ≅
      actualCanonicalModuleAtlasLine G := by
  let g := originalProjection (p := p) (S := S)
  let H := actualCanonicalModuleFrame_baseChange (S := S) F
  have hOpen (y : changedScheme (p := p) (S := S)) :
      g ⁻¹ᵁ (F (g y)).originalOpen = (H y).originalOpen := by
    let frame := F (g y)
    let := frame.ground
    exact (frame.scalarChange_originalOpen (frame.line.affineBaseChange S)
      (frame.line.affineBaseChangeCoefficient S)).symm
  refine actualCanonicalModuleAtlasLine_pullback_of_affineOverlapTransitions g F H hOpen ?_ ≪≫
    actualCanonicalModuleAtlasLine_choiceIso H G
  intro y z hV
  exact scalarChangeTransition F y z hV

/-- Changing the target choice of actual frames commutes with scalar change
of the original atlas. -/
theorem actualCanonicalModuleAtlasLine_baseChangeIso_targetChoice
    (G H : ∀ y : changedScheme (p := p) (S := S),
      ActualRelativeCanonicalModuleFrame (changedGroundProjection (p := p) (S := S)) y) :
    actualCanonicalModuleAtlasLine_baseChangeIso F G ≪≫
      actualCanonicalModuleAtlasLine_choiceIso G H =
      actualCanonicalModuleAtlasLine_baseChangeIso F H := by
  unfold actualCanonicalModuleAtlasLine_baseChangeIso
  rw [Iso.trans_assoc, actualCanonicalModuleAtlasLine_choiceIso_trans]

private theorem frameCover {Y : Scheme.{0}} {S : Type} [CommRing S]
    {q : Y ⟶ Spec (CommRingCat.of S)} (F : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y) :
    iSup (fun y => (F y).originalOpen) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  exact Opens.mem_iSup.mpr ⟨y, (F y).originalOpen_mem⟩

set_option maxHeartbeats 500000 in
-- The actual atlas constructor uses the same selected tuples and the same congruence.
private theorem baseChangeIso_to_transport_hom
    (hOpen : let g := originalProjection (p := p) (S := S)
      ∀ y, g ⁻¹ᵁ (F (g y)).originalOpen =
        (actualCanonicalModuleFrame_baseChange (S := S) F y).originalOpen)
    (hTransition : let g := originalProjection (p := p) (S := S)
      let G := actualCanonicalModuleFrame_baseChange (S := S) F
      let H := fun y => (G y).originalOpen
      ∀ i j,
        ((changedScheme (p := p) (S := S)).presheaf.map
          (homOfLE (inf_le_inf (hOpen i).ge (hOpen j).ge)).op)
          (actualZariskiGluedLine_restrictTransition (fun x => (F x).originalOpen)
            (actualCanonicalModuleIndexedTransition F) g (g i) (g j)) =
          (actualCanonicalModuleIndexedTransition G i j :
            Γ(changedScheme (p := p) (S := S), H i ⊓ H j))) :
    let g := originalProjection (p := p) (S := S)
    let G := actualCanonicalModuleFrame_baseChange (S := S) F
    (actualCanonicalModuleAtlasLine_baseChangeIso F G).hom =
      actualZariskiGluedLine_pullbackAlignedHom (fun x => (F x).originalOpen)
        (actualCanonicalModuleIndexedTransition F) g g (fun y => (G y).originalOpen)
        (actualCanonicalModuleIndexedTransition G) hOpen hTransition := by
  intro g G
  let comp := actualCanonicalModuleAtlasLine_pullback_of_frames F g G hOpen hTransition
  have h : actualCanonicalModuleAtlasLine_baseChangeIso F G =
      comp ≪≫ actualCanonicalModuleAtlasLine_choiceIso G G := rfl
  rw [h, actualCanonicalModuleAtlasLine_choiceIso_refl, Iso.trans_refl]
  rfl

set_option maxHeartbeats 650000 in
-- The two selected atlases are reindexed inside the same actual pair of chart families.
private theorem baseChangeIso_sourceChoice_to_transport
    (E : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) :
    let g := originalProjection (p := p) (S := S)
    let F' := actualCanonicalModuleFrame_baseChange (S := S) F
    let E' := actualCanonicalModuleFrame_baseChange (S := S) E
    (Scheme.Modules.pullback g).mapIso (actualCanonicalModuleAtlasLine_choiceIso F E) ≪≫
        actualCanonicalModuleAtlasLine_baseChangeIso E E' =
      actualCanonicalModuleAtlasLine_baseChangeIso F F' ≪≫
        actualCanonicalModuleAtlasLine_choiceIso F' E' := by
  intro g F' E'
  let Y := changedScheme (p := p) (S := S)
  let A := actualCanonicalModulePairFrames F E
  let B := actualCanonicalModulePairFrames F' E'
  let U (k : X ⊕ X) := (A k).originalOpen
  let V (k : Y ⊕ Y) := (B k).originalOpen
  let a := actualCanonicalModuleIndexedTransition A
  let b := actualCanonicalModuleIndexedTransition B
  let r : Y ⊕ Y → X ⊕ X := Sum.map g g
  have hOp (k : Y ⊕ Y) : g ⁻¹ᵁ U (r k) = V k := by
    cases k with
    | inl y => exact (scalarFrame_originalOpen (F (g y))).symm
    | inr y => exact (scalarFrame_originalOpen (E (g y))).symm
  have hTr (i j : Y ⊕ Y) :
      Y.presheaf.map (homOfLE (inf_le_inf (hOp i).ge (hOp j).ge)).op
        (actualZariskiGluedLine_restrictTransition U a g (r i) (r j)) = b i j := by
    cases i with
    | inl y =>
      cases j with
      | inl z => exact scalarFramePair_alignment (F (g z)) (F (g y))
      | inr z => exact scalarFramePair_alignment (E (g z)) (F (g y))
    | inr y =>
      cases j with
      | inl z => exact scalarFramePair_alignment (F (g z)) (E (g y))
      | inr z => exact scalarFramePair_alignment (E (g z)) (E (g y))
  let comparison := actualZariskiGluedLine_pullbackAlignedHom U a g r V b hOp hTr
  let oldF := actualCanonicalModuleIndexedLine_subcoverIso A Sum.inl (frameCover F)
  let oldE := actualCanonicalModuleIndexedLine_subcoverIso A Sum.inr (frameCover E)
  let newF := actualCanonicalModuleIndexedLine_subcoverIso B Sum.inl (frameCover F')
  let newE := actualCanonicalModuleIndexedLine_subcoverIso B Sum.inr (frameCover E')
  let mapF := actualCanonicalModuleAtlasLine_baseChangeIso F F'
  let mapE := actualCanonicalModuleAtlasLine_baseChangeIso E E'
  have hF : (Scheme.Modules.pullback g).map oldF.hom ≫ mapF.hom = comparison ≫ newF.hom := by
    have h := actualZariskiGluedLine_pullbackAlignedHom_subcover U a g r V b hOp hTr
      Sum.inl Sum.inl g rfl (fun y => hOp (.inl y)) (fun y z => hTr (.inl y) (.inl z))
    have hMap : mapF.hom = actualZariskiGluedLine_pullbackAlignedHom (fun x => (F x).originalOpen)
        (actualCanonicalModuleIndexedTransition F) g g (fun y => (F' y).originalOpen)
        (actualCanonicalModuleIndexedTransition F') (fun y => hOp (.inl y))
        (fun y z => hTr (.inl y) (.inl z)) :=
      baseChangeIso_to_transport_hom F _ _
    rw [hMap]
    exact h
  have hE : (Scheme.Modules.pullback g).map oldE.hom ≫ mapE.hom = comparison ≫ newE.hom := by
    have h := actualZariskiGluedLine_pullbackAlignedHom_subcover U a g r V b hOp hTr
      Sum.inr Sum.inr g rfl (fun y => hOp (.inr y)) (fun y z => hTr (.inr y) (.inr z))
    have hMap : mapE.hom = actualZariskiGluedLine_pullbackAlignedHom (fun x => (E x).originalOpen)
        (actualCanonicalModuleIndexedTransition E) g g (fun y => (E' y).originalOpen)
        (actualCanonicalModuleIndexedTransition E') (fun y => hOp (.inr y))
        (fun y z => hTr (.inr y) (.inr z)) :=
      baseChangeIso_to_transport_hom E _ _
    rw [hMap]
    exact h
  have hOld : actualCanonicalModuleAtlasLine_choiceIso F E = oldF.symm ≪≫ oldE :=
    actualCanonicalModuleIndexedLine_choiceIso_eq_pairFrames F E (frameCover F) (frameCover E)
  have hNew : actualCanonicalModuleAtlasLine_choiceIso F' E' = newF.symm ≪≫ newE :=
    actualCanonicalModuleIndexedLine_choiceIso_eq_pairFrames F' E' (frameCover F') (frameCover E')
  rw [hOld, hNew]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  change (Scheme.Modules.pullback g).map (oldF.inv ≫ oldE.hom) ≫ mapE.hom =
    mapF.hom ≫ newF.inv ≫ newE.hom
  apply (cancel_epi ((Scheme.Modules.pullback g).map oldF.hom)).mp
  calc
    _ = (Scheme.Modules.pullback g).map oldE.hom ≫ mapE.hom := by
      rw [← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]
    _ = comparison ≫ newE.hom := hE
    _ = (comparison ≫ newF.hom) ≫ newF.inv ≫ newE.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [← hF, Category.assoc]

/-- Changing the source atlas commutes with the actual scalar-change
comparison into any chosen target atlas. -/
theorem actualCanonicalModuleAtlasLine_baseChangeIso_sourceChoice
    (E : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
    (G : ∀ y : changedScheme (p := p) (S := S),
      ActualRelativeCanonicalModuleFrame (changedGroundProjection (p := p) (S := S)) y) :
    (Scheme.Modules.pullback (originalProjection (p := p) (S := S))).mapIso
      (actualCanonicalModuleAtlasLine_choiceIso F E) ≪≫
      actualCanonicalModuleAtlasLine_baseChangeIso E G =
        actualCanonicalModuleAtlasLine_baseChangeIso F G := by
  let F' := actualCanonicalModuleFrame_baseChange (S := S) F
  let E' := actualCanonicalModuleFrame_baseChange (S := S) E
  rw [← actualCanonicalModuleAtlasLine_baseChangeIso_targetChoice E E' G, ← Iso.trans_assoc,
    baseChangeIso_sourceChoice_to_transport (S := S) F E, Iso.trans_assoc,
    actualCanonicalModuleAtlasLine_choiceIso_trans,
    actualCanonicalModuleAtlasLine_baseChangeIso_targetChoice]

/-- A changed affine presentation with the normalized comparison of its
fundamental differential to the original. -/
structure NormalizedScalarFrame {x : X} (frame : ActualRelativeCanonicalModuleFrame p x) where
  line :
    letI := frame.ground
    ActualRelativeAffineCanonicalLine S (S ⊗[R] frame.ring)
  comparison :
    letI := frame.ground
    (S ⊗[R] frame.ring) ⊗[frame.ring] frame.line.coefficientModule ≃ₗ[S ⊗[R] frame.ring]
      line.coefficientModule
  fundamental :
    letI := frame.ground
    PreservesBaseChangedFundamental frame.line line comparison

namespace NormalizedScalarFrame

/-- The standard scalar extension, for either original affine presentation. -/
def standard {x : X} (frame : ActualRelativeCanonicalModuleFrame p x) :
    NormalizedScalarFrame (S := S) frame :=
  letI := frame.ground
  ⟨frame.line.affineBaseChange S, frame.line.affineBaseChangeCoefficient S,
    frame.line.affineBaseChangeCoefficient_preservesFundamental S⟩

/-- Realize a normalized changed affine presentation on the actual inverse-image chart. -/
def changedFrame {y : changedScheme (p := p) (S := S)}
    {frame : ActualRelativeCanonicalModuleFrame p (originalProjection (p := p) (S := S) y)}
    (data : NormalizedScalarFrame (S := S) frame) :
    ActualRelativeCanonicalModuleFrame (changedGroundProjection (p := p) (S := S)) y :=
  frame.scalarChange data.line data.comparison

omit [X.IsSeparated] in
private theorem changedFrame_open {y : changedScheme (p := p) (S := S)}
    {frame : ActualRelativeCanonicalModuleFrame p (originalProjection (p := p) (S := S) y)}
    (data : NormalizedScalarFrame (S := S) frame) :
    data.changedFrame.originalOpen =
      (originalProjection (p := p) (S := S)) ⁻¹ᵁ frame.originalOpen :=
  frame.scalarChange_originalOpen data.line data.comparison

end NormalizedScalarFrame

set_option maxHeartbeats 650000 in
-- Both affine overlap coefficient comparisons use the original cartesian section rings.
private theorem normalized_scalarPair_alignment {y z : changedScheme (p := p) (S := S)}
    {F : ActualRelativeCanonicalModuleFrame p (originalProjection (p := p) (S := S) z)}
    {G : ActualRelativeCanonicalModuleFrame p (originalProjection (p := p) (S := S) y)}
    (dF : NormalizedScalarFrame (S := S) F) (dG : NormalizedScalarFrame (S := S) G) :
    let g := originalProjection (p := p) (S := S)
    let W := G.originalOpen ⊓ F.originalOpen
    let V := dG.changedFrame.originalOpen ⊓ dF.changedFrame.originalOpen
    let hW := G.originalOpen_isAffine.inf F.originalOpen_isAffine
    let hV := dG.changedFrame.originalOpen_isAffine.inf dF.changedFrame.originalOpen_isAffine
    let h : V ≤ g ⁻¹ᵁ W := inf_le_inf dG.changedFrame_open.le dF.changedFrame_open.le
    ((changedScheme (p := p) (S := S)).presheaf.map (homOfLE h).op)
        (g.app W (F.transition G hW inf_le_right inf_le_left : Γ(X, W))) =
      (dF.changedFrame.transition dG.changedFrame hV inf_le_right inf_le_left :
        Γ(changedScheme (p := p) (S := S), V)) := by
  intro g W V hW hV h
  have e : g ⁻¹ᵁ W = V :=
    congrArg₂ (· ⊓ ·) dG.changedFrame_open.symm dF.changedFrame_open.symm
  have hV' : IsAffineOpen (g ⁻¹ᵁ W) := e.symm ▸ hV
  have i' : g ⁻¹ᵁ W ≤ dF.changedFrame.originalOpen := e.le.trans inf_le_right
  have j' : g ⁻¹ᵁ W ≤ dG.changedFrame.originalOpen := e.le.trans inf_le_left
  obtain ⟨eF, hMF, hFF⟩ := scalarChange_overlapComparison hW F dF.line dF.comparison
    hV' inf_le_right i' dF.fundamental
  obtain ⟨eG, hMG, hFG⟩ := scalarChange_overlapComparison hW G dG.line dG.comparison
    hV' inf_le_left j' dG.fundamental
  have hScalar : g.app W (F.transition G hW inf_le_right inf_le_left : Γ(X, W)) =
      (dF.changedFrame.transition dG.changedFrame hV' i' j' :
        Γ(changedScheme (p := p) (S := S), g ⁻¹ᵁ W)) :=
    transition_scalarChange (IsPullback.of_hasPullback p (baseChangeMap R S))
      hW hV' F G dF.changedFrame dG.changedFrame inf_le_right inf_le_left i' j'
      eF eG hMF hMG hFF hFG
  rw [hScalar]
  exact dF.changedFrame.transition_restrict dG.changedFrame hV' hV i' j' h

set_option maxHeartbeats 650000 in
-- The joint atlas contains both normalized changed presentations, with the same old indices.
/-- Every system of genuine normalized scalar comparisons gives the same
canonical inverse-image map when expressed in its actual changed frame atlas. -/
theorem actualCanonicalModuleAtlasLine_baseChangeIso_normalized
    (data : ∀ y : changedScheme (p := p) (S := S), NormalizedScalarFrame (S := S) (F
      (originalProjection (p := p) (S := S) y))) :
    let g := originalProjection (p := p) (S := S)
    let Q := fun y => (data y).changedFrame
    let U := fun x => (F x).originalOpen
    let V := fun y => (Q y).originalOpen
    let u := actualCanonicalModuleIndexedTransition F
    let v := actualCanonicalModuleIndexedTransition Q
    ∃ (hOpen : ∀ y, g ⁻¹ᵁ U (g y) = V y)
      (hTransition : ∀ i j,
        (changedScheme (p := p) (S := S)).presheaf.map
          (homOfLE (inf_le_inf (hOpen i).ge (hOpen j).ge)).op
          (actualZariskiGluedLine_restrictTransition U u g (g i) (g j)) = v i j),
      (actualCanonicalModuleAtlasLine_baseChangeIso F Q).hom =
        actualZariskiGluedLine_pullbackAlignedHom U u g g V v hOpen hTransition := by
  intro g Q U V u v
  let Y := changedScheme (p := p) (S := S)
  let d₀ (y : Y) := NormalizedScalarFrame.standard (S := S) (F (g y))
  let H := actualCanonicalModuleFrame_baseChange (S := S) F
  let A := actualCanonicalModulePairFrames H Q
  let W (k : Y ⊕ Y) := (A k).originalOpen
  let w := actualCanonicalModuleIndexedTransition A
  let r : Y ⊕ Y → X := Sum.elim (fun y => g y) (fun y => g y)
  have hOp (k : Y ⊕ Y) : g ⁻¹ᵁ U (r k) = W k := by
    cases k with
    | inl y => exact (d₀ y).changedFrame_open.symm
    | inr y => exact (data y).changedFrame_open.symm
  have hTr (i j : Y ⊕ Y) :
      Y.presheaf.map (homOfLE (inf_le_inf (hOp i).ge (hOp j).ge)).op
        (actualZariskiGluedLine_restrictTransition U u g (r i) (r j)) = w i j := by
    cases i with
    | inl y =>
      cases j with
      | inl z => exact normalized_scalarPair_alignment (d₀ z) (d₀ y)
      | inr z => exact normalized_scalarPair_alignment (data z) (d₀ y)
    | inr y =>
      cases j with
      | inl z => exact normalized_scalarPair_alignment (d₀ z) (data y)
      | inr z => exact normalized_scalarPair_alignment (data z) (data y)
  let cmp := actualZariskiGluedLine_pullbackAlignedHom U u g r W w hOp hTr
  let eH := actualCanonicalModuleIndexedLine_subcoverIso A Sum.inl (frameCover H)
  let eQ := actualCanonicalModuleIndexedLine_subcoverIso A Sum.inr (frameCover Q)
  let mapH := actualCanonicalModuleAtlasLine_baseChangeIso F H
  have hH : mapH.hom = cmp ≫ eH.hom := by
    have hh := actualZariskiGluedLine_pullbackAlignedHom_subcover U u g r W w hOp hTr
      id Sum.inl g rfl (fun y => hOp (.inl y)) (fun y z => hTr (.inl y) (.inl z))
    have hh' := baseChangeIso_to_transport_hom F (fun y => hOp (.inl y))
      (fun y z => hTr (.inl y) (.inl z))
    rw [hh']
    change (Scheme.Modules.pullback g).map (𝟙 (actualCanonicalModuleAtlasLine F)) ≫ _ = _ at hh
    rw [(Scheme.Modules.pullback g).map_id, Category.id_comp] at hh
    exact hh
  let hV (y : Y) : g ⁻¹ᵁ U (g y) = V y := hOp (.inr y)
  let hv (y z : Y) := hTr (.inr y) (.inr z)
  refine ⟨hV, hv, ?_⟩
  have hQ : actualZariskiGluedLine_pullbackAlignedHom U u g g V v hV hv = cmp ≫ eQ.hom := by
    have hh := actualZariskiGluedLine_pullbackAlignedHom_subcover U u g r W w hOp hTr
      id Sum.inr g rfl hV hv
    change (Scheme.Modules.pullback g).map (𝟙 (actualCanonicalModuleAtlasLine F)) ≫ _ = _ at hh
    rw [(Scheme.Modules.pullback g).map_id, Category.id_comp] at hh
    exact hh
  have hChoice : actualCanonicalModuleAtlasLine_choiceIso H Q = eH.symm ≪≫ eQ :=
    actualCanonicalModuleIndexedLine_choiceIso_eq_pairFrames H Q (frameCover H) (frameCover Q)
  rw [← actualCanonicalModuleAtlasLine_baseChangeIso_targetChoice F H Q, hChoice, hQ]
  change mapH.hom ≫ eH.inv ≫ eQ.hom = cmp ≫ eQ.hom
  rw [hH]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
