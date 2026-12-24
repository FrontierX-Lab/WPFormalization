import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSchemeIso
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiGluedLineSubcoverNaturality

/-! Exact composition of relative curve isomorphisms on the actual
canonical atlas when the intermediate frame family is transported. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualRelativeCanonicalModuleFrame

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
  (e : Y ≅ X) (he : e.hom ≫ p = q)
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)

/-- The intended intermediate atlas for transport along the given
relative isomorphism. -/
def actualCanonicalModuleAtlas_transportIsoFrames
    (y : Y) : ActualRelativeCanonicalModuleFrame q y :=
  (F (e.hom y)).transportIso e he

private abbrev chartOpens {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (x : X) :=
  (F x).originalOpen

private theorem familyIso_aligned :
    let G := actualCanonicalModuleAtlas_transportIsoFrames e he F
    ∃ (hOpen : ∀ y, e.hom ⁻¹ᵁ chartOpens F (e.hom y) = chartOpens G y)
      (hTransition : ∀ y z,
        Y.presheaf.map (homOfLE (inf_le_inf (hOpen y).ge (hOpen z).ge)).op
            (actualZariskiGluedLine_restrictTransition (chartOpens F)
              (actualCanonicalModuleIndexedTransition F) e.hom (e.hom y) (e.hom z)) =
          actualCanonicalModuleIndexedTransition G y z),
      (actualCanonicalModuleAtlasLine_familyIso e he F G).hom =
        actualZariskiGluedLine_pullbackAlignedHom (chartOpens F)
          (actualCanonicalModuleIndexedTransition F) e.hom e.hom (chartOpens G)
          (actualCanonicalModuleIndexedTransition G) hOpen hTransition := by
  intro G
  have hOpen (y : Y) : e.hom ⁻¹ᵁ chartOpens F (e.hom y) = chartOpens G y :=
    ((F (e.hom y)).transportIso_originalOpen e he).symm
  have hTr (y z : Y) :
      Y.presheaf.map (homOfLE (inf_le_inf (hOpen y).ge (hOpen z).ge)).op
          (actualZariskiGluedLine_restrictTransition (chartOpens F)
            (actualCanonicalModuleIndexedTransition F) e.hom (e.hom y) (e.hom z)) =
        actualCanonicalModuleIndexedTransition G y z := by
    let W := chartOpens F (e.hom y) ⊓ chartOpens F (e.hom z)
    let V := chartOpens G y ⊓ chartOpens G z
    have hw : IsAffineOpen W :=
      (F (e.hom y)).originalOpen_isAffine.inf (F (e.hom z)).originalOpen_isAffine
    have hv : IsAffineOpen V := (G y).originalOpen_isAffine.inf (G z).originalOpen_isAffine
    have hEq : e.hom ⁻¹ᵁ W = V := congrArg₂ (· ⊓ ·) (hOpen y) (hOpen z)
    have hImg : IsAffineOpen (e.hom ⁻¹ᵁ W) := hEq.symm ▸ hv
    have hz : e.hom ⁻¹ᵁ W ≤ (G z).originalOpen := hEq.le.trans inf_le_right
    have hy : e.hom ⁻¹ᵁ W ≤ (G y).originalOpen := hEq.le.trans inf_le_left
    have h := (F (e.hom z)).transportIso_transition e he (F (e.hom y)) hw hImg
      inf_le_right inf_le_left hz hy
    change (Y.presheaf.map (homOfLE hEq.ge).op)
      (e.hom.app W (actualCanonicalModuleIndexedTransition F (e.hom y) (e.hom z))) = _
    change e.hom.app W (actualCanonicalModuleIndexedTransition F (e.hom y) (e.hom z)) =
      ((G z).transition (G y) hImg hz hy : Γ(Y, e.hom ⁻¹ᵁ W)) at h
    rw [h]
    exact (G z).transition_restrict (G y) hImg hv hz hy hEq.ge
  refine ⟨hOpen, hTr, ?_⟩
  let c := actualCanonicalModuleAtlasLine_pullback_of_frames F e.hom G hOpen hTr
  have h : actualCanonicalModuleAtlasLine_familyIso e he F G =
      c ≪≫ actualCanonicalModuleAtlasLine_choiceIso G G := rfl
  rw [h, actualCanonicalModuleAtlasLine_choiceIso_refl, Iso.trans_refl]
  rfl

omit [Y.IsSeparated] in
private theorem frameCover (F : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y) :
    iSup (chartOpens F) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  exact Opens.mem_iSup.mpr ⟨y, (F y).originalOpen_mem⟩

set_option maxHeartbeats 800000 in
-- The joint atlas checks mixed transitions of both frame presentations.
/-- A target atlas with the same opens and unit-one normalization gives
the aligned pullback map for an actual relative family isomorphism. -/
theorem actualCanonicalModuleAtlasLine_familyIso_aligned
    (H : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)
    (hOpen : ∀ y, e.hom ⁻¹ᵁ chartOpens F (e.hom y) = chartOpens H y)
    (hUnit : ∀ (y : Y) {W : Y.Opens} (hW : IsAffineOpen W)
      (i : W ≤ chartOpens (actualCanonicalModuleAtlas_transportIsoFrames e he F) y)
      (j : W ≤ chartOpens H y),
      (actualCanonicalModuleAtlas_transportIsoFrames e he F y).transition (H y) hW i j = 1) :
    ∃ (hTransition : ∀ y z,
        Y.presheaf.map (homOfLE (inf_le_inf (hOpen y).ge (hOpen z).ge)).op
            (actualZariskiGluedLine_restrictTransition (chartOpens F)
              (actualCanonicalModuleIndexedTransition F) e.hom (e.hom y) (e.hom z)) =
          actualCanonicalModuleIndexedTransition H y z),
      (actualCanonicalModuleAtlasLine_familyIso e he F H).hom =
        actualZariskiGluedLine_pullbackAlignedHom (chartOpens F)
          (actualCanonicalModuleIndexedTransition F) e.hom e.hom (chartOpens H)
          (actualCanonicalModuleIndexedTransition H) hOpen hTransition := by
  let G := actualCanonicalModuleAtlas_transportIsoFrames e he F
  let A := actualCanonicalModulePairFrames G H
  let U := chartOpens F
  let V := fun k : Y ⊕ Y => (A k).originalOpen
  let u := actualCanonicalModuleIndexedTransition F
  let v := actualCanonicalModuleIndexedTransition A
  let idx : Y ⊕ Y → Y := Sum.elim id id
  let r : Y ⊕ Y → X := e.hom ∘ idx
  have hG (y : Y) : e.hom ⁻¹ᵁ U (e.hom y) = (G y).originalOpen :=
    ((F (e.hom y)).transportIso_originalOpen e he).symm
  have hA (k : Y ⊕ Y) : e.hom ⁻¹ᵁ U (r k) = V k := by
    cases k with
    | inl y => exact hG y
    | inr y => exact hOpen y
  have toA (k : Y ⊕ Y) {W : Y.Opens} (hW : IsAffineOpen W)
      (i : W ≤ (G (idx k)).originalOpen) (j : W ≤ (A k).originalOpen) :
      (G (idx k)).transition (A k) hW i j = 1 := by
    cases k with
    | inl y => exact (G y).transition_refl hW i
    | inr y => exact hUnit y hW i j
  have fromA (k : Y ⊕ Y) {W : Y.Opens} (hW : IsAffineOpen W)
      (i : W ≤ (G (idx k)).originalOpen) (j : W ≤ (A k).originalOpen) :
      (A k).transition (G (idx k)) hW j i = 1 := by
    have h := (G (idx k)).transition_trans (A k) (G (idx k)) hW i j i
    rw [toA k hW i j, one_mul, (G (idx k)).transition_refl] at h
    exact h
  have hTr (i j : Y ⊕ Y) : Y.presheaf.map (homOfLE (inf_le_inf (hA i).ge (hA j).ge)).op
      (actualZariskiGluedLine_restrictTransition U u e.hom (r i) (r j)) = v i j := by
    let W := U (r i) ⊓ U (r j)
    let W' := V i ⊓ V j
    have hW : IsAffineOpen W :=
      (F (r i)).originalOpen_isAffine.inf (F (r j)).originalOpen_isAffine
    have hW' : IsAffineOpen W' := (A i).originalOpen_isAffine.inf (A j).originalOpen_isAffine
    have hEq : e.hom ⁻¹ᵁ W = W' := congrArg₂ (· ⊓ ·) (hA i) (hA j)
    have hV : IsAffineOpen (e.hom ⁻¹ᵁ W) := hEq.symm ▸ hW'
    have hi : e.hom ⁻¹ᵁ W ≤ (G (idx i)).originalOpen :=
      ((TopologicalSpace.Opens.map e.hom.base).monotone inf_le_left).trans (hG (idx i)).le
    have hj : e.hom ⁻¹ᵁ W ≤ (G (idx j)).originalOpen :=
      ((TopologicalSpace.Opens.map e.hom.base).monotone inf_le_right).trans (hG (idx j)).le
    have h := (F (r j)).transportIso_transition e he (F (r i)) hW hV
      inf_le_right inf_le_left hj hi
    change Y.presheaf.map (homOfLE hEq.ge).op
      (e.hom.app W (u (r i) (r j))) = _
    change e.hom.app W (u (r i) (r j)) =
      ((G (idx j)).transition (G (idx i)) hV hj hi : Γ(Y, e.hom ⁻¹ᵁ W)) at h
    rw [h, (G (idx j)).transition_restrict (G (idx i)) hV hW' hj hi hEq.ge]
    congr 1
    let gi := hEq.ge.trans hi
    let gj := hEq.ge.trans hj
    change (G (idx j)).transition (G (idx i)) hW' gj gi =
      (A j).transition (A i) hW' inf_le_right inf_le_left
    rw [← (A j).transition_trans (G (idx j)) (A i) hW' inf_le_right gj inf_le_left,
      fromA j hW' gj inf_le_right, one_mul,
      ← (G (idx j)).transition_trans (G (idx i)) (A i) hW' gj gi inf_le_left,
      toA i hW' gi inf_le_left, mul_one]
  let cmp := actualZariskiGluedLine_pullbackAlignedHom U u e.hom r V v hA hTr
  let eG := actualCanonicalModuleIndexedLine_subcoverIso A Sum.inl (frameCover G)
  let eH := actualCanonicalModuleIndexedLine_subcoverIso A Sum.inr (frameCover H)
  have alignG := familyIso_aligned e he F
  obtain ⟨h₀, hT₀, alignG⟩ := alignG
  let hT (i j : Y) := hTr (.inr i) (.inr j)
  refine ⟨hT, ?_⟩
  have hMapG : (actualCanonicalModuleAtlasLine_familyIso e he F G).hom = cmp ≫ eG.hom := by
    have h := actualZariskiGluedLine_pullbackAlignedHom_subcover U u e.hom r V v hA hTr
      id Sum.inl e.hom rfl (fun i => hA (.inl i)) (fun i j => hTr (.inl i) (.inl j))
    change (Scheme.Modules.pullback e.hom).map (𝟙 (actualCanonicalModuleAtlasLine F)) ≫ _ = _ at h
    rw [(Scheme.Modules.pullback e.hom).map_id, Category.id_comp] at h
    rw [alignG]
    exact h
  have hMapH : actualZariskiGluedLine_pullbackAlignedHom U u e.hom e.hom
      (chartOpens H) (actualCanonicalModuleIndexedTransition H) hOpen hT = cmp ≫ eH.hom := by
    have h := actualZariskiGluedLine_pullbackAlignedHom_subcover U u e.hom r V v hA hTr
      id Sum.inr e.hom rfl hOpen hT
    change (Scheme.Modules.pullback e.hom).map (𝟙 (actualCanonicalModuleAtlasLine F)) ≫ _ = _ at h
    rw [(Scheme.Modules.pullback e.hom).map_id, Category.id_comp] at h
    exact h
  have hChoice : actualCanonicalModuleAtlasLine_choiceIso G H = eG.symm ≪≫ eH :=
    actualCanonicalModuleIndexedLine_choiceIso_eq_pairFrames G H (frameCover G) (frameCover H)
  rw [← actualCanonicalModuleAtlasLine_familyIso_targetChoice e he F G H, hChoice, hMapH]
  change (actualCanonicalModuleAtlasLine_familyIso e he F G).hom ≫ eG.inv ≫ eH.hom =
    cmp ≫ eH.hom
  rw [hMapG]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem transportPairAlignment {y z : Y}
    (A : ActualRelativeCanonicalModuleFrame p (e.hom y))
    (B : ActualRelativeCanonicalModuleFrame p (e.hom z)) :
    let A' := A.transportIso e he
    let B' := B.transportIso e he
    let W := A.originalOpen ⊓ B.originalOpen
    let V := A'.originalOpen ⊓ B'.originalOpen
    let hW := A.originalOpen_isAffine.inf B.originalOpen_isAffine
    let hV := A'.originalOpen_isAffine.inf B'.originalOpen_isAffine
    let h : V ≤ e.hom ⁻¹ᵁ W :=
      inf_le_inf (A.transportIso_originalOpen e he).le (B.transportIso_originalOpen e he).le
    Y.presheaf.map (homOfLE h).op (e.hom.app W (B.transition A hW inf_le_right inf_le_left)) =
      (B'.transition A' hV inf_le_right inf_le_left : Γ(Y, V)) := by
  intro A' B' W V hW hV h
  have hEq : e.hom ⁻¹ᵁ W = V :=
    congrArg₂ (· ⊓ ·) (A.transportIso_originalOpen e he).symm
      (B.transportIso_originalOpen e he).symm
  have hImg : IsAffineOpen (e.hom ⁻¹ᵁ W) := hEq.symm ▸ hV
  have hj : e.hom ⁻¹ᵁ W ≤ B'.originalOpen := hEq.le.trans inf_le_right
  have hi : e.hom ⁻¹ᵁ W ≤ A'.originalOpen := hEq.le.trans inf_le_left
  rw [B.transportIso_transition e he A hW hImg inf_le_right inf_le_left hj hi]
  exact B'.transition_restrict A' hImg hV hj hi h

set_option maxHeartbeats 700000 in
-- The two selected atlas maps are restrictions of the original transported pair.
private theorem familyIso_sourceChoice_to_transport
    (E : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) :
    let F' := actualCanonicalModuleAtlas_transportIsoFrames e he F
    let E' := actualCanonicalModuleAtlas_transportIsoFrames e he E
    (Scheme.Modules.pullback e.hom).mapIso (actualCanonicalModuleAtlasLine_choiceIso F E) ≪≫
        actualCanonicalModuleAtlasLine_familyIso e he E E' =
      actualCanonicalModuleAtlasLine_familyIso e he F F' ≪≫
        actualCanonicalModuleAtlasLine_choiceIso F' E' := by
  intro F' E'
  let A := actualCanonicalModulePairFrames F E
  let B := actualCanonicalModulePairFrames F' E'
  let U (k : X ⊕ X) := (A k).originalOpen
  let V (k : Y ⊕ Y) := (B k).originalOpen
  let a := actualCanonicalModuleIndexedTransition A
  let b := actualCanonicalModuleIndexedTransition B
  let r : Y ⊕ Y → X ⊕ X := Sum.map e.hom e.hom
  have hOp (k : Y ⊕ Y) : e.hom ⁻¹ᵁ U (r k) = V k := by
    cases k with
    | inl y => exact ((F (e.hom y)).transportIso_originalOpen e he).symm
    | inr y => exact ((E (e.hom y)).transportIso_originalOpen e he).symm
  have hTr (i j : Y ⊕ Y) :
      Y.presheaf.map (homOfLE (inf_le_inf (hOp i).ge (hOp j).ge)).op
        (actualZariskiGluedLine_restrictTransition U a e.hom (r i) (r j)) = b i j := by
    cases i <;> cases j
    · exact transportPairAlignment e he (F (e.hom _)) (F (e.hom _))
    · exact transportPairAlignment e he (F (e.hom _)) (E (e.hom _))
    · exact transportPairAlignment e he (E (e.hom _)) (F (e.hom _))
    · exact transportPairAlignment e he (E (e.hom _)) (E (e.hom _))
  let comparison := actualZariskiGluedLine_pullbackAlignedHom U a e.hom r V b hOp hTr
  let oldF := actualCanonicalModuleIndexedLine_subcoverIso A Sum.inl (frameCover F)
  let oldE := actualCanonicalModuleIndexedLine_subcoverIso A Sum.inr (frameCover E)
  let newF := actualCanonicalModuleIndexedLine_subcoverIso B Sum.inl (frameCover F')
  let newE := actualCanonicalModuleIndexedLine_subcoverIso B Sum.inr (frameCover E')
  let mapF := actualCanonicalModuleAtlasLine_familyIso e he F F'
  let mapE := actualCanonicalModuleAtlasLine_familyIso e he E E'
  obtain ⟨hF₀, hF₁, hMapF⟩ := familyIso_aligned e he F
  obtain ⟨hE₀, hE₁, hMapE⟩ := familyIso_aligned e he E
  have hF : (Scheme.Modules.pullback e.hom).map oldF.hom ≫ mapF.hom = comparison ≫ newF.hom := by
    have h := actualZariskiGluedLine_pullbackAlignedHom_subcover U a e.hom r V b hOp hTr
      Sum.inl Sum.inl e.hom rfl (fun y => hOp (.inl y)) (fun y z => hTr (.inl y) (.inl z))
    change (Scheme.Modules.pullback e.hom).map oldF.hom ≫
      (actualCanonicalModuleAtlasLine_familyIso e he F F').hom = _
    rw [hMapF]
    exact h
  have hE : (Scheme.Modules.pullback e.hom).map oldE.hom ≫ mapE.hom = comparison ≫ newE.hom := by
    have h := actualZariskiGluedLine_pullbackAlignedHom_subcover U a e.hom r V b hOp hTr
      Sum.inr Sum.inr e.hom rfl (fun y => hOp (.inr y)) (fun y z => hTr (.inr y) (.inr z))
    change (Scheme.Modules.pullback e.hom).map oldE.hom ≫
      (actualCanonicalModuleAtlasLine_familyIso e he E E').hom = _
    rw [hMapE]
    exact h
  have hOld : actualCanonicalModuleAtlasLine_choiceIso F E = oldF.symm ≪≫ oldE :=
    actualCanonicalModuleIndexedLine_choiceIso_eq_pairFrames F E (frameCover F) (frameCover E)
  have hNew : actualCanonicalModuleAtlasLine_choiceIso F' E' = newF.symm ≪≫ newE :=
    actualCanonicalModuleIndexedLine_choiceIso_eq_pairFrames F' E' (frameCover F') (frameCover E')
  rw [hOld, hNew]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  change (Scheme.Modules.pullback e.hom).map (oldF.inv ≫ oldE.hom) ≫ mapE.hom =
    mapF.hom ≫ newF.inv ≫ newE.hom
  apply (cancel_epi ((Scheme.Modules.pullback e.hom).map oldF.hom)).mp
  calc
    _ = (Scheme.Modules.pullback e.hom).map oldE.hom ≫ mapE.hom := by
      rw [← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]
    _ = comparison ≫ newE.hom := hE
    _ = (comparison ≫ newF.hom) ≫ newF.inv ≫ newE.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [← hF, Category.assoc]

/-- The actual family isomorphism commutes with changing its source
canonical atlas, for every chosen target atlas. -/
theorem actualCanonicalModuleAtlasLine_familyIso_sourceChoice
    (E : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
    (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y) :
    (Scheme.Modules.pullback e.hom).mapIso (actualCanonicalModuleAtlasLine_choiceIso F E) ≪≫
      actualCanonicalModuleAtlasLine_familyIso e he E G =
      actualCanonicalModuleAtlasLine_familyIso e he F G := by
  let F' := actualCanonicalModuleAtlas_transportIsoFrames e he F
  let E' := actualCanonicalModuleAtlas_transportIsoFrames e he E
  rw [← actualCanonicalModuleAtlasLine_familyIso_targetChoice e he E E' G, ← Iso.trans_assoc,
    familyIso_sourceChoice_to_transport e he F E, Iso.trans_assoc,
    actualCanonicalModuleAtlasLine_choiceIso_trans,
    actualCanonicalModuleAtlasLine_familyIso_targetChoice]

variable {Z : Scheme.{0}} [Z.IsSeparated] {r : Z ⟶ Spec (CommRingCat.of R)}
  (d : Z ≅ Y) (hd : d.hom ≫ q = r)

include he hd in
omit [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated] in
private theorem composite_ground : (d ≪≫ e).hom ≫ p = r := by
  rw [Iso.trans_hom, Category.assoc, he, hd]

set_option maxHeartbeats 550000 in
-- Component equality uses the actual twice-transported family in the shared target.
private theorem familyIso_comp_to_transport :
    let G := actualCanonicalModuleAtlas_transportIsoFrames e he F
    let H := actualCanonicalModuleAtlas_transportIsoFrames d hd G
    (Scheme.Modules.pullback d.hom).mapIso (actualCanonicalModuleAtlasLine_familyIso e he F G) ≪≫
        actualCanonicalModuleAtlasLine_familyIso d hd G H =
      (Scheme.Modules.pullbackComp d.hom e.hom).app (actualCanonicalModuleAtlasLine F) ≪≫
        actualCanonicalModuleAtlasLine_familyIso (d ≪≫ e) (composite_ground e he d hd) F H := by
  intro G H
  let k := d ≪≫ e
  let hk := composite_ground e he d hd
  have hFrames : actualCanonicalModuleAtlas_transportIsoFrames k hk F = H := by
    funext z
    exact (transportIso_comp e he d hd (F (e.hom (d.hom z)))).symm
  obtain ⟨hOe, hTe, hAlignE⟩ := familyIso_aligned e he F
  obtain ⟨hOd, hTd, hAlignD⟩ := familyIso_aligned d hd G
  have hComp := familyIso_aligned k hk F
  rw [hFrames] at hComp
  obtain ⟨hOk, hTk, hAlignK⟩ := hComp
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  rw [hAlignE, hAlignD, hAlignK]
  have h := actualZariskiGluedLine_pullbackAlignedHom_comp (chartOpens F)
    (actualCanonicalModuleIndexedTransition F) e.hom d.hom e.hom d.hom
    (chartOpens G) (actualCanonicalModuleIndexedTransition G)
    (chartOpens H) (actualCanonicalModuleIndexedTransition H)
    hOe hTe hOd hTd hOk hTk
  change _ = (Scheme.Modules.pullbackComp d.hom e.hom).hom.app
    (actualCanonicalModuleAtlasLine F) ≫
      actualZariskiGluedLine_pullbackAlignedHom (chartOpens F)
        (actualCanonicalModuleIndexedTransition F) (d.hom ≫ e.hom) (e.hom ∘ d.hom)
        (chartOpens H) (actualCanonicalModuleIndexedTransition H) hOk hTk
  rw [h]
  let M := actualZariskiGluedLine (chartOpens F) (actualCanonicalModuleIndexedTransition F)
  let comparison :=
    (Scheme.Modules.pullback d.hom).map
      (actualZariskiGluedLine_pullbackAlignedHom (chartOpens F)
        (actualCanonicalModuleIndexedTransition F) e.hom e.hom
        (chartOpens G) (actualCanonicalModuleIndexedTransition G) hOe hTe) ≫
      actualZariskiGluedLine_pullbackAlignedHom (chartOpens G)
        (actualCanonicalModuleIndexedTransition G) d.hom d.hom
        (chartOpens H) (actualCanonicalModuleIndexedTransition H) hOd hTd
  exact (Iso.hom_inv_id_assoc ((Scheme.Modules.pullbackComp d.hom e.hom).app M) comparison).symm

/-- Exact composition of the original relative isomorphism comparisons,
with any final atlas and the genuinely transported intermediate atlas. -/
theorem actualCanonicalModuleAtlasLine_familyIso_comp
    (H : ∀ z : Z, ActualRelativeCanonicalModuleFrame r z) :
    let G := actualCanonicalModuleAtlas_transportIsoFrames e he F
    (Scheme.Modules.pullback d.hom).mapIso (actualCanonicalModuleAtlasLine_familyIso e he F G) ≪≫
        actualCanonicalModuleAtlasLine_familyIso d hd G H =
      (Scheme.Modules.pullbackComp d.hom e.hom).app (actualCanonicalModuleAtlasLine F) ≪≫
        actualCanonicalModuleAtlasLine_familyIso (d ≪≫ e) (composite_ground e he d hd) F H := by
  intro G
  let H₀ := actualCanonicalModuleAtlas_transportIsoFrames d hd G
  rw [← actualCanonicalModuleAtlasLine_familyIso_targetChoice d hd G H₀ H,
    ← Iso.trans_assoc, familyIso_comp_to_transport e he F d hd, Iso.trans_assoc,
    actualCanonicalModuleAtlasLine_familyIso_targetChoice]

end WP.AlgebraicGeometry.MarkedCurves
