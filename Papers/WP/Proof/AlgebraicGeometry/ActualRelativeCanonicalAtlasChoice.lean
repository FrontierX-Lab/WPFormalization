import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleGluing

/-! The original affine canonical coefficient modules give the same glued
line for any covering choice of their actual frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} {ι κ : Type} {P : ι → X}
  (F : ∀ s, ActualRelativeCanonicalModuleFrame p (P s))

private abbrev O (i : ι) := (F i).originalOpen
private abbrev res {U V : X.Opens} (h : V ≤ U) := X.presheaf.map (homOfLE h).op

private theorem overlapAffine (i j : ι) : IsAffineOpen (O F i ⊓ O F j) :=
  (F i).originalOpen_isAffine.inf (F j).originalOpen_isAffine

/-- The comparison of actual frame coefficients on the genuine overlap of any two charts. -/
def actualCanonicalModuleIndexedTransition (i j : ι) : Γ(X, O F i ⊓ O F j) :=
  (F j).transition (F i) (overlapAffine F i j) inf_le_right inf_le_left

private theorem transition_restrict (i j : ι) {V : X.Opens}
    (hV : IsAffineOpen V) (h : V ≤ O F i ⊓ O F j) :
    res h (actualCanonicalModuleIndexedTransition F i j) =
      ((F j).transition (F i) hV (h.trans inf_le_right) (h.trans inf_le_left) : Γ(X, V)) :=
  (F j).transition_restrict (F i) (overlapAffine F i j) hV inf_le_right inf_le_left h

private theorem transition_diag (i : ι) :
    res (show O F i ≤ O F i ⊓ O F i from le_inf le_rfl le_rfl)
      (actualCanonicalModuleIndexedTransition F i i) = 1 := by
  rw [transition_restrict F i i (F i).originalOpen_isAffine]
  rw [(F i).transition_refl (F i).originalOpen_isAffine le_rfl]
  rfl

private theorem transition_cocycle (i j k : ι) :
    let W := O F i ⊓ (O F j ⊓ O F k)
    res (show W ≤ O F i ⊓ O F j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (actualCanonicalModuleIndexedTransition F i j) *
      res (show W ≤ O F j ⊓ O F k from inf_le_right)
        (actualCanonicalModuleIndexedTransition F j k) =
    res (show W ≤ O F i ⊓ O F k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (actualCanonicalModuleIndexedTransition F i k) := by
  intro W
  let hW : IsAffineOpen W := (F i).originalOpen_isAffine.inf (overlapAffine F j k)
  let h₁ : W ≤ O F i := inf_le_left
  let h₂ : W ≤ O F j := inf_le_right.trans inf_le_left
  let h₃ : W ≤ O F k := inf_le_right.trans inf_le_right
  rw [transition_restrict F i j hW, transition_restrict F j k hW, transition_restrict F i k hW]
  change ((F j).transition (F i) hW h₂ h₁ : Γ(X, W)) *
    ((F k).transition (F j) hW h₃ h₂ : Γ(X, W)) =
    ((F k).transition (F i) hW h₃ h₁ : Γ(X, W))
  rw [mul_comm]
  exact congrArg Units.val ((F k).transition_trans (F j) (F i) hW h₃ h₂ h₁)

/-- The module sheaf glued from an indexed family of actual canonical frames. -/
def actualCanonicalModuleIndexedLine : X.Modules :=
  actualZariskiGluedLine (O F) (actualCanonicalModuleIndexedTransition F)

/-- The two choices of a covering family of actual frames give isomorphic
module sheaves through the comparison sections on their joint cover. -/
def actualCanonicalModuleIndexedLine_choiceIso {Q : κ → X}
    (G : ∀ s, ActualRelativeCanonicalModuleFrame p (Q s))
    (hF : iSup (O F) = ⊤) (hG : iSup (O G) = ⊤) :
    actualCanonicalModuleIndexedLine F ≅ actualCanonicalModuleIndexedLine G := by
  let A : ∀ s : ι ⊕ κ, ActualRelativeCanonicalModuleFrame p (Sum.elim P Q s) := fun s =>
    match s with
    | .inl i => F i
    | .inr k => G k
  exact (actualZariskiGluedLine_subcoverIso (O A) (actualCanonicalModuleIndexedTransition A)
    (transition_diag A) (transition_cocycle A) Sum.inl hF).symm ≪≫
    actualZariskiGluedLine_subcoverIso (O A) (actualCanonicalModuleIndexedTransition A)
      (transition_diag A) (transition_cocycle A) Sum.inr hG

/-- For the actual total curve, the chosen original affine frames do not
affect the isomorphism class of the glued canonical line. -/
def actualCanonicalModuleAtlasLine_choiceIso
    (F G : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) :
    actualCanonicalModuleAtlasLine F ≅ actualCanonicalModuleAtlasLine G := by
  have hF : iSup (O F) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (F x).originalOpen_mem⟩
  have hG : iSup (O G) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (G x).originalOpen_mem⟩
  exact actualCanonicalModuleIndexedLine_choiceIso F G hF hG

/-- On an actual open subscheme, the canonical line obtained from these
frames is glued by the restrictions of their original comparison sections. -/
def actualCanonicalModuleIndexedLine_restrictIso {Y : Scheme.{0}} (f : Y ⟶ X)
    [IsOpenImmersion f] :
    (actualCanonicalModuleIndexedLine F).restrict f ≅
      actualZariskiGluedLine (fun i => f ⁻¹ᵁ O F i)
        (actualZariskiGluedLine_restrictTransition (O F)
          (actualCanonicalModuleIndexedTransition F) f) :=
  actualZariskiGluedLine_restrictIso (O F) (actualCanonicalModuleIndexedTransition F) f

/-- Restriction of the original canonical module atlas to an open immersion
uses the original comparison sections restricted to the actual inverse images. -/
def actualCanonicalModuleAtlasLine_restrictIso
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) {Y : Scheme.{0}}
    (f : Y ⟶ X) [IsOpenImmersion f] :
    (actualCanonicalModuleAtlasLine F).restrict f ≅
      actualZariskiGluedLine (fun i => f ⁻¹ᵁ O F i)
        (actualZariskiGluedLine_restrictTransition (O F)
          (actualCanonicalModuleIndexedTransition F) f) :=
  actualCanonicalModuleIndexedLine_restrictIso F f

/-- Pulling back a canonical line glued from a covering family of actual affine
frames uses the actual pullbacks of their original comparison sections. -/
def actualCanonicalModuleIndexedLine_pullbackIso {Y : Scheme.{0}} (f : Y ⟶ X)
    (hcover : iSup (O F) = ⊤) :
    (Scheme.Modules.pullback f).obj (actualCanonicalModuleIndexedLine F) ≅
      actualZariskiGluedLine (fun i => f ⁻¹ᵁ O F i)
        (actualZariskiGluedLine_restrictTransition (O F)
          (actualCanonicalModuleIndexedTransition F) f) :=
  actualZariskiGluedLine_pullbackIso (O F) (actualCanonicalModuleIndexedTransition F)
    (transition_diag F) (transition_cocycle F) f hcover

/-- The original nodal module atlas pulls back to the line given by
its pulled-back comparison sections under an arbitrary scheme morphism. -/
def actualCanonicalModuleAtlasLine_pullbackIso
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) {Y : Scheme.{0}}
    (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj (actualCanonicalModuleAtlasLine F) ≅
      actualZariskiGluedLine (fun i => f ⁻¹ᵁ O F i)
        (actualZariskiGluedLine_restrictTransition (O F)
          (actualCanonicalModuleIndexedTransition F) f) := by
  apply actualCanonicalModuleIndexedLine_pullbackIso
  apply eq_top_iff.mpr
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, (F x).originalOpen_mem⟩

/-- Once the actual comparison sections on a transported atlas are
identified with the pulled-back sections, its canonical line is the
inverse image of the original canonical module atlas. -/
def actualCanonicalModuleAtlasLine_pullback_of_frames
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
    {S : Type} [CommRing S] {Y : Scheme.{0}} [Y.IsSeparated]
    {q : Y ⟶ Spec (CommRingCat.of S)} (f : Y ⟶ X)
    (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)
    (hOpen : ∀ y, f ⁻¹ᵁ O F (f y) = O G y)
    (hTransition : ∀ y z,
      (Y.presheaf.map
        (homOfLE (inf_le_inf (hOpen y).ge (hOpen z).ge)).op)
        (actualZariskiGluedLine_restrictTransition (O F)
          (actualCanonicalModuleIndexedTransition F) f (f y) (f z)) =
      actualCanonicalModuleIndexedTransition G y z) :
    (Scheme.Modules.pullback f).obj (actualCanonicalModuleAtlasLine F) ≅
      actualCanonicalModuleAtlasLine G := by
  have hCover : iSup (fun y : Y => f ⁻¹ᵁ O F (f y)) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, (hOpen y).symm ▸ (G y).originalOpen_mem⟩
  exact actualCanonicalModuleAtlasLine_pullbackIso F f ≪≫
    actualZariskiGluedLine_pullback_subcoverIso (O F) (actualCanonicalModuleIndexedTransition F)
      (transition_diag F) (transition_cocycle F) f f hCover ≪≫
    actualZariskiGluedLine_congr (fun y : Y => f ⁻¹ᵁ O F (f y))
      (fun y z => actualZariskiGluedLine_restrictTransition (O F)
        (actualCanonicalModuleIndexedTransition F) f (f y) (f z))
      (actualCanonicalModuleIndexedTransition G) hOpen hTransition

private abbrev PackedFrame (p : X ⟶ Spec (CommRingCat.of R)) :=
  Σ x : X, ActualRelativeCanonicalModuleFrame p x

private def pairFrames {Q : κ → X} (G : ∀ k, ActualRelativeCanonicalModuleFrame p (Q k)) :
    ∀ s : ι ⊕ κ, ActualRelativeCanonicalModuleFrame p (Sum.elim P Q s)
  | .inl i => F i
  | .inr k => G k

omit [X.IsSeparated] in
private theorem pairFrames_cover {Q : κ → X} (G : ∀ k, ActualRelativeCanonicalModuleFrame p (Q k))
    (hF : iSup (O F) = ⊤) : iSup (O (pairFrames F G)) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup (O F) from hF ▸ Opens.mem_top x)
  exact Opens.mem_iSup.mpr ⟨Sum.inl i, hi⟩

private theorem cancelCommonFactor {C : Type*} [Category* C] {A B U V : C}
    (e : A ≅ B) (l : B ≅ U) (r : B ≅ V) :
    l.symm ≪≫ r = (e ≪≫ l).symm ≪≫ (e ≪≫ r) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]

/-- The comparison of actual canonical lines is transitive through any
third covering frame family. -/
theorem actualCanonicalModuleIndexedLine_choiceIso_trans {ν : Type} {Q : κ → X} {P' : ν → X}
    (G : ∀ k, ActualRelativeCanonicalModuleFrame p (Q k))
    (H : ∀ l, ActualRelativeCanonicalModuleFrame p (P' l))
    (hF : iSup (O F) = ⊤) (hG : iSup (O G) = ⊤) (hH : iSup (O H) = ⊤) :
    actualCanonicalModuleIndexedLine_choiceIso F G hF hG ≪≫
      actualCanonicalModuleIndexedLine_choiceIso G H hG hH =
        actualCanonicalModuleIndexedLine_choiceIso F H hF hH := by
  let I := ((ι ⊕ κ) ⊕ (κ ⊕ ν)) ⊕ (ι ⊕ ν)
  let data : I → PackedFrame p :=
    Sum.elim (Sum.elim (fun s => ⟨Sum.elim P Q s, pairFrames F G s⟩)
        (fun s => ⟨Sum.elim Q P' s, pairFrames G H s⟩))
      (fun s => ⟨Sum.elim P P' s, pairFrames F H s⟩)
  let K := Quotient (Setoid.ker data)
  let D : K → PackedFrame p := Quotient.lift data (fun _ _ h => h)
  let A (k : K) : ActualRelativeCanonicalModuleFrame p (D k).1 := (D k).2
  let qFG : ι ⊕ κ → K := fun s => Quotient.mk _ (.inl (.inl s))
  let qGH : κ ⊕ ν → K := fun s => Quotient.mk _ (.inl (.inr s))
  let qFH : ι ⊕ ν → K := fun s => Quotient.mk _ (.inr s)
  let u := actualCanonicalModuleIndexedTransition A
  let eFG := actualZariskiGluedLine_subcoverIso (O A) u (transition_diag A) (transition_cocycle A)
    qFG (pairFrames_cover F G hF)
  let eGH := actualZariskiGluedLine_subcoverIso (O A) u (transition_diag A) (transition_cocycle A)
    qGH (pairFrames_cover G H hG)
  let eFH := actualZariskiGluedLine_subcoverIso (O A) u (transition_diag A) (transition_cocycle A)
    qFH (pairFrames_cover F H hF)
  let lFG := actualZariskiGluedLine_subcoverIso (O (pairFrames F G))
    (actualCanonicalModuleIndexedTransition (pairFrames F G)) (transition_diag (pairFrames F G))
    (transition_cocycle (pairFrames F G)) Sum.inl hF
  let rFG := actualZariskiGluedLine_subcoverIso (O (pairFrames F G))
    (actualCanonicalModuleIndexedTransition (pairFrames F G)) (transition_diag (pairFrames F G))
    (transition_cocycle (pairFrames F G)) Sum.inr hG
  let lGH := actualZariskiGluedLine_subcoverIso (O (pairFrames G H))
    (actualCanonicalModuleIndexedTransition (pairFrames G H)) (transition_diag (pairFrames G H))
    (transition_cocycle (pairFrames G H)) Sum.inl hG
  let rGH := actualZariskiGluedLine_subcoverIso (O (pairFrames G H))
    (actualCanonicalModuleIndexedTransition (pairFrames G H)) (transition_diag (pairFrames G H))
    (transition_cocycle (pairFrames G H)) Sum.inr hH
  let lFH := actualZariskiGluedLine_subcoverIso (O (pairFrames F H))
    (actualCanonicalModuleIndexedTransition (pairFrames F H)) (transition_diag (pairFrames F H))
    (transition_cocycle (pairFrames F H)) Sum.inl hF
  let rFH := actualZariskiGluedLine_subcoverIso (O (pairFrames F H))
    (actualCanonicalModuleIndexedTransition (pairFrames F H)) (transition_diag (pairFrames F H))
    (transition_cocycle (pairFrames F H)) Sum.inr hH
  let eF := actualZariskiGluedLine_subcoverIso (O A) u (transition_diag A) (transition_cocycle A)
    (qFG ∘ Sum.inl) hF
  let eG := actualZariskiGluedLine_subcoverIso (O A) u (transition_diag A) (transition_cocycle A)
    (qFG ∘ Sum.inr) hG
  let eH := actualZariskiGluedLine_subcoverIso (O A) u (transition_diag A) (transition_cocycle A)
    (qGH ∘ Sum.inr) hH
  have eqF : qFG ∘ Sum.inl = qFH ∘ Sum.inl := by
    funext i
    exact Quotient.sound rfl
  have eqG : qFG ∘ Sum.inr = qGH ∘ Sum.inl := by
    funext k
    exact Quotient.sound rfl
  have eqH : qGH ∘ Sum.inr = qFH ∘ Sum.inr := by
    funext l
    exact Quotient.sound rfl
  have hFG₁ : eF = eFG ≪≫ lFG :=
    actualZariskiGluedLine_subcoverIso_comp (O A) u (transition_diag A) (transition_cocycle A)
      qFG Sum.inl (pairFrames_cover F G hF) hF
  have hFG₂ : eG = eFG ≪≫ rFG :=
    actualZariskiGluedLine_subcoverIso_comp (O A) u (transition_diag A) (transition_cocycle A)
      qFG Sum.inr (pairFrames_cover F G hF) hG
  have hGH₁ : eG = eGH ≪≫ lGH := by
    apply Iso.ext
    exact eq_of_heq (actualZariskiGluedLine_subcoverHom_heq (O A) u eqG)
  have hGH₂ : eH = eGH ≪≫ rGH :=
    actualZariskiGluedLine_subcoverIso_comp (O A) u (transition_diag A) (transition_cocycle A)
      qGH Sum.inr (pairFrames_cover G H hG) hH
  have hFH₁ : eF = eFH ≪≫ lFH := by
    apply Iso.ext
    exact eq_of_heq (actualZariskiGluedLine_subcoverHom_heq (O A) u eqF)
  have hFH₂ : eH = eFH ≪≫ rFH := by
    apply Iso.ext
    exact eq_of_heq (actualZariskiGluedLine_subcoverHom_heq (O A) u eqH)
  change (lFG.symm ≪≫ rFG) ≪≫ (lGH.symm ≪≫ rGH) = lFH.symm ≪≫ rFH
  rw [cancelCommonFactor eFG, cancelCommonFactor eGH, cancelCommonFactor eFH,
    ← hFG₁, ← hFG₂, ← hGH₁, ← hGH₂, ← hFH₁, ← hFH₂]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- The actual comparison from a covering frame family to itself is the identity. -/
theorem actualCanonicalModuleIndexedLine_choiceIso_refl (hF : iSup (O F) = ⊤) :
    actualCanonicalModuleIndexedLine_choiceIso F F hF hF = Iso.refl _ := by
  let e := actualCanonicalModuleIndexedLine_choiceIso F F hF hF
  have h : e ≪≫ e = e := actualCanonicalModuleIndexedLine_choiceIso_trans F F F hF hF hF
  apply Iso.ext
  have h' : e.hom ≫ e.hom = e.hom ≫ 𝟙 _ := by
    simpa only [Iso.trans_hom, Category.comp_id] using congrArg Iso.hom h
  exact (cancel_epi e.hom).mp h'

omit [X.IsSeparated] in
private theorem fullFrameCover (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) :
    iSup (O F) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, (F x).originalOpen_mem⟩

/-- The original canonical atlas comparison for the same chosen frames
is the identity. -/
theorem actualCanonicalModuleAtlasLine_choiceIso_refl
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) :
    actualCanonicalModuleAtlasLine_choiceIso F F = Iso.refl _ :=
  actualCanonicalModuleIndexedLine_choiceIso_refl F (fullFrameCover F)

/-- Comparison of actual original canonical atlases composes through
any intermediary choice of original affine frames. -/
theorem actualCanonicalModuleAtlasLine_choiceIso_trans
    (F G H : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) :
    actualCanonicalModuleAtlasLine_choiceIso F G ≪≫ actualCanonicalModuleAtlasLine_choiceIso G H =
      actualCanonicalModuleAtlasLine_choiceIso F H :=
  actualCanonicalModuleIndexedLine_choiceIso_trans F G H
    (fullFrameCover F) (fullFrameCover G) (fullFrameCover H)

/-- Restricting an actual framed canonical atlas to a covering subfamily
gives its gluer with the indexed restricted frames. -/
def actualCanonicalModuleIndexedLine_subcoverIso {ν : Type} (r : ν → ι)
    (h : iSup (fun i => O F (r i)) = ⊤) :
    actualCanonicalModuleIndexedLine F ≅ actualCanonicalModuleIndexedLine (fun i => F (r i)) :=
  actualZariskiGluedLine_subcoverIso (O F) (actualCanonicalModuleIndexedTransition F)
    (transition_diag F) (transition_cocycle F) r h

/-- The jointly indexed actual frame family of two atlases. -/
def actualCanonicalModulePairFrames {Q : κ → X}
    (G : ∀ k, ActualRelativeCanonicalModuleFrame p (Q k)) :
    ∀ s : ι ⊕ κ, ActualRelativeCanonicalModuleFrame p (Sum.elim P Q s) :=
  pairFrames F G

/-- In the joint atlas the chosen comparison is the inverse of one
chart selection followed by the other selection. -/
theorem actualCanonicalModuleIndexedLine_choiceIso_eq_pairFrames {Q : κ → X}
    (G : ∀ k, ActualRelativeCanonicalModuleFrame p (Q k))
    (hF : iSup (O F) = ⊤) (hG : iSup (O G) = ⊤) :
    actualCanonicalModuleIndexedLine_choiceIso F G hF hG =
      (actualCanonicalModuleIndexedLine_subcoverIso (actualCanonicalModulePairFrames F G)
        Sum.inl hF).symm ≪≫
      actualCanonicalModuleIndexedLine_subcoverIso (actualCanonicalModulePairFrames F G)
        Sum.inr hG :=
  rfl

/-- A genuine covering subfamily of the actual inverse-image canonical
charts computes the pullback via the original overlap sections. -/
def actualCanonicalModuleIndexedLine_pullback_subcoverIso {Y : Scheme.{0}} (f : Y ⟶ X)
    (hcover : iSup (O F) = ⊤) (r : κ → ι)
    (hsubcover : iSup (fun k => f ⁻¹ᵁ O F (r k)) = ⊤) :
    (Scheme.Modules.pullback f).obj (actualCanonicalModuleIndexedLine F) ≅
      actualZariskiGluedLine (fun k => f ⁻¹ᵁ O F (r k))
        (fun k l => actualZariskiGluedLine_restrictTransition
          (O F) (actualCanonicalModuleIndexedTransition F) f (r k) (r l)) :=
  actualCanonicalModuleIndexedLine_pullbackIso F f hcover ≪≫
    actualZariskiGluedLine_pullback_subcoverIso (O F) (actualCanonicalModuleIndexedTransition F)
      (transition_diag F) (transition_cocycle F) f r hsubcover

/-- Read a section of an indexed actual canonical atlas in the
coefficient of one of its covering frames. -/
def actualCanonicalModuleIndexedLine_sectionFrame {V : X.Opens} {i : ι}
    (h : V ≤ O F i) :
    Γ(actualCanonicalModuleIndexedLine F, V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
  actualZariskiGluedLine_sectionFrame (O F) (actualCanonicalModuleIndexedTransition F)
    (transition_diag F) (transition_cocycle F) h

set_option maxHeartbeats 1550000 in
-- Use the actual compatible tuple in the two original frames of the joint atlas.
/-- On an actual common subopen, comparing two covering canonical
atlases reads exactly the original cross-chart transition unit. -/
theorem actualCanonicalModuleIndexedLine_choiceIso_sectionFrame {Q : κ → X}
    (G : ∀ k, ActualRelativeCanonicalModuleFrame p (Q k))
    (hF : iSup (O F) = ⊤) (hG : iSup (O G) = ⊤)
    {V : X.Opens} {i : ι} {k : κ} (hi : V ≤ O F i) (hk : V ≤ O G k)
    (t : Γ(actualCanonicalModuleIndexedLine F, V)) :
    actualCanonicalModuleIndexedLine_sectionFrame G hk
        ((actualCanonicalModuleIndexedLine_choiceIso F G hF hG).hom.val.app (op V) t) =
      res (le_inf hk hi) (actualCanonicalModuleIndexedTransition
        (actualCanonicalModulePairFrames F G) (Sum.inr k) (Sum.inl i)) *
      actualCanonicalModuleIndexedLine_sectionFrame F hi t := by
  let A := actualCanonicalModulePairFrames F G
  exact actualZariskiGluedLine_compareSubcover_sectionFrame (O A)
    (actualCanonicalModuleIndexedTransition A) (transition_diag A) (transition_cocycle A)
    Sum.inl Sum.inr hF hG hi hk t

/-- The affine restriction of an indexed canonical comparison section is
the actual comparison of the two original affine charts on that ring. -/
theorem actualCanonicalModuleIndexedTransition_restrict (i j : ι) {V : X.Opens}
    (hV : IsAffineOpen V) (h : V ≤ O F i ⊓ O F j) :
    res h (actualCanonicalModuleIndexedTransition F i j) =
      ((F j).transition (F i) hV (h.trans inf_le_right) (h.trans inf_le_left) : Γ(X, V)) :=
  transition_restrict F i j hV h

/-- Read an actual selected frame of the glued inverse-image atlas
in its coefficient on the original inverse-image open. -/
def actualCanonicalModuleIndexedLine_pullbackSubcoverSectionFrame {Y : Scheme.{0}}
    (f : Y ⟶ X) (r : κ → ι) {V : Y.Opens} {k : κ} (h : V ≤ f ⁻¹ᵁ O F (r k)) :
    Γ(actualZariskiGluedLine (fun k => f ⁻¹ᵁ O F (r k))
        (fun k l => actualZariskiGluedLine_restrictTransition (O F)
          (actualCanonicalModuleIndexedTransition F) f (r k) (r l)), V) ≃ₗ[Γ(Y, V)] Γ(Y, V) :=
  actualZariskiGluedLine_sectionFrame (fun k => f ⁻¹ᵁ O F (r k))
    (fun k l => actualZariskiGluedLine_restrictTransition (O F)
      (actualCanonicalModuleIndexedTransition F) f (r k) (r l))
    (fun k => actualZariskiGluedLine_pullbackTransition_diag (O F)
      (actualCanonicalModuleIndexedTransition F) (transition_diag F) f (r k))
    (fun k l m => actualZariskiGluedLine_pullbackTransition_cocycle (O F)
      (actualCanonicalModuleIndexedTransition F) (transition_cocycle F) f (r k) (r l) (r m)) h

set_option maxHeartbeats 900000 in
-- Read the adjoint of the actual pullback and then retain the original chart.
/-- Reading a pulled-back indexed canonical atlas in a selected
frame applies the actual scheme map to the corresponding original coefficient. -/
theorem actualCanonicalModuleIndexedLine_pullback_subcoverAdjoint_sectionFrame
    {Y : Scheme.{0}} (f : Y ⟶ X) (hF : iSup (O F) = ⊤)
    (r : κ → ι) (hG : iSup (fun k => f ⁻¹ᵁ O F (r k)) = ⊤)
    {V : X.Opens} {k : κ} (h : V ≤ O F (r k))
    (t : Γ(actualCanonicalModuleIndexedLine F, V)) :
    actualCanonicalModuleIndexedLine_pullbackSubcoverSectionFrame F f r
      (k := k) (f.preimage_mono h)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        (actualCanonicalModuleIndexedLine_pullback_subcoverIso F f hF r hG).hom).val.app
          (op V) t) =
      f.app V (actualCanonicalModuleIndexedLine_sectionFrame F h t) := by
  let Q := fun i => f ⁻¹ᵁ O F i
  let v := actualZariskiGluedLine_restrictTransition
    (O F) (actualCanonicalModuleIndexedTransition F) f
  let e := actualCanonicalModuleIndexedLine_pullbackIso F f hF
  let s := actualZariskiGluedLine_pullback_subcoverIso (O F)
    (actualCanonicalModuleIndexedTransition F) (transition_diag F) (transition_cocycle F) f r hG
  change actualCanonicalModuleIndexedLine_pullbackSubcoverSectionFrame F f r
      (k := k) (f.preimage_mono h)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        (e.hom ≫ s.hom)).val.app (op V) t) = _
  rw [Adjunction.homEquiv_naturality_right]
  have he : ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) e.hom =
      actualZariskiGluedLine_pullbackAdjoint (O F) (actualCanonicalModuleIndexedTransition F) f :=
    Equiv.apply_symm_apply _ _
  rw [he]
  let a := (actualZariskiGluedLine_pullbackAdjoint (O F)
    (actualCanonicalModuleIndexedTransition F) f).val.app (op V) t
  exact (actualZariskiGluedLine_subcoverHom_sectionFrame Q v
    (actualZariskiGluedLine_pullbackTransition_diag (O F)
      (actualCanonicalModuleIndexedTransition F) (transition_diag F) f)
    (actualZariskiGluedLine_pullbackTransition_cocycle (O F)
      (actualCanonicalModuleIndexedTransition F) (transition_cocycle F) f)
    r k (f.preimage_mono h) a).trans
      (actualZariskiGluedLine_pullbackAdjoint_sectionFrame (O F)
        (actualCanonicalModuleIndexedTransition F) (transition_diag F)
        (transition_cocycle F) f h t)

/-- Identifying a selected inverse-image frame with its actual target
frame preserves the coefficient on every common subopen. -/
theorem actualCanonicalModuleIndexedLine_pullbackSubcoverCongr_sectionFrame
    {Y : Scheme.{0}} [Y.IsSeparated] {q : Y ⟶ Spec (CommRingCat.of R)} {Q : κ → Y}
    (G : ∀ k, ActualRelativeCanonicalModuleFrame q (Q k))
    (f : Y ⟶ X) (r : κ → ι)
    (hOpen : ∀ k, f ⁻¹ᵁ O F (r k) = (G k).originalOpen)
    (hTransition : ∀ i j, Y.presheaf.map (homOfLE (inf_le_inf (hOpen i).ge (hOpen j).ge)).op
      (actualZariskiGluedLine_restrictTransition (O F)
        (actualCanonicalModuleIndexedTransition F) f (r i) (r j)) =
        actualCanonicalModuleIndexedTransition G i j)
    {V : Y.Opens} {k : κ} (h : V ≤ f ⁻¹ᵁ O F (r k))
    (t : Γ(actualZariskiGluedLine (fun k => f ⁻¹ᵁ O F (r k))
        (fun k l => actualZariskiGluedLine_restrictTransition (O F)
          (actualCanonicalModuleIndexedTransition F) f (r k) (r l)), V)) :
    actualCanonicalModuleIndexedLine_sectionFrame G (h.trans (hOpen k).le)
      ((actualZariskiGluedLine_congr (fun k => f ⁻¹ᵁ O F (r k))
        (fun k l => actualZariskiGluedLine_restrictTransition (O F)
          (actualCanonicalModuleIndexedTransition F) f (r k) (r l))
        (actualCanonicalModuleIndexedTransition G) hOpen hTransition).hom.val.app (op V) t) =
      actualCanonicalModuleIndexedLine_pullbackSubcoverSectionFrame F f r h t :=
  actualZariskiGluedLine_congr_sectionFrame (fun k => f ⁻¹ᵁ O F (r k)) _
    (fun k => actualZariskiGluedLine_pullbackTransition_diag (O F)
      (actualCanonicalModuleIndexedTransition F) (transition_diag F) f (r k))
    (fun k l m => actualZariskiGluedLine_pullbackTransition_cocycle (O F)
      (actualCanonicalModuleIndexedTransition F) (transition_cocycle F) f (r k) (r l) (r m))
    (actualCanonicalModuleIndexedTransition G) hOpen hTransition
    (transition_diag G) (transition_cocycle G) h t

end WP.AlgebraicGeometry.MarkedCurves
