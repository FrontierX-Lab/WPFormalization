import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFrameScalarAssociatorFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiGluedLineAlignedPasting

/-! The actual canonical comparison for a composite scalar extension is
the comparison obtained by applying the two scalar extensions in succession. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualRelativeCanonicalModuleFrame

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  [Algebra S T] [Algebra R T] [IsScalarTower R S T] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)}

private abbrev scalarMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private theorem scalarChangeSeparated {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{0}} [X.IsSeparated] (p : X ⟶ Spec (CommRingCat.of R)) :
    (pullback p (scalarMap R S)).IsSeparated := by
  constructor
  rw [← terminal.comp_from (pullback.snd p (scalarMap R S))]
  infer_instance

attribute [local instance] scalarChangeSeparated

private abbrev firstTotal := pullback p (scalarMap R S)
private abbrev directTotal := pullback p (scalarMap R T)
private abbrev firstGround := pullback.snd p (scalarMap R S)
private abbrev secondTotal := pullback (firstGround (S := S) (p := p)) (scalarMap S T)
private abbrev secondGround := pullback.snd (firstGround (S := S) (p := p)) (scalarMap S T)

private abbrev first := pullback.fst p (scalarMap R S)
private abbrev second := pullback.fst (firstGround (S := S) (p := p)) (scalarMap S T)
private abbrev direct := pullback.fst p (scalarMap R T)
private abbrev associator := actualAffineScalarPullbackCompIso (S := S) (T := T) p

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)

set_option maxHeartbeats 650000 in
-- The actual aligned transition proof is kept separate from the sheaf comparison.
/-- The canonical comparison for the composite scalar change agrees with
successive comparisons on the actual transported frame atlases. -/
theorem actualCanonicalModuleAtlasLine_baseChangeIso_comp_transported :
    let g := second (S := S) (T := T) (p := p)
    let α := associator (S := S) (T := T) (p := p)
    let hα := actualAffineScalarPullbackCompIso_snd (S := S) (T := T) p
    let F₁ := actualCanonicalModuleFrame_baseChange (S := S) F
    let F₂ := actualCanonicalModuleFrame_baseChange (S := T) F₁
    let D := actualCanonicalModuleAtlas_scalarCompositionFrames F S (T := T)
    (actualCanonicalModuleAtlasScalarCompositionPullback (S := S) (T := T) p).app
        (actualCanonicalModuleAtlasLine F) ≪≫
      (Scheme.Modules.pullback g).mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F F₁) ≪≫
      actualCanonicalModuleAtlasLine_baseChangeIso F₁ F₂ =
    (Scheme.Modules.pullback α.hom).mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F D) ≪≫
      actualCanonicalModuleAtlasLine_familyIso α hα D F₂ := by
  intro g α hα F₁ F₂ D
  let f := first (S := S) (p := p)
  let f₀ := direct (T := T) (p := p)
  let Y := firstTotal (S := S) (p := p)
  let Y₀ := directTotal (T := T) (p := p)
  let Z := secondTotal (S := S) (T := T) (p := p)
  let U := fun x => (F x).originalOpen
  let V₁ := fun y => (F₁ y).originalOpen
  let V₂ := fun z => (F₂ z).originalOpen
  let V₀ := fun y => (D y).originalOpen
  let u := actualCanonicalModuleIndexedTransition F
  let v₁ := actualCanonicalModuleIndexedTransition F₁
  let v₂ := actualCanonicalModuleIndexedTransition F₂
  let v₀ := actualCanonicalModuleIndexedTransition D
  let a := actualCanonicalModuleAtlasLine_baseChangeIso F F₁
  let b := actualCanonicalModuleAtlasLine_baseChangeIso F₁ F₂
  let a₀ := actualCanonicalModuleAtlasLine_baseChangeIso F D
  let b₀ := actualCanonicalModuleAtlasLine_familyIso α hα D F₂
  have aA : ActualZariskiGluedLineAligned U u f f V₁ v₁ a := by
    obtain ⟨h, t, e⟩ := actualCanonicalModuleAtlasLine_baseChangeIso_normalized F
      (fun y : Y => NormalizedScalarFrame.standard (S := S) (F (f y)))
    exact ⟨h, t, e⟩
  have bA : ActualZariskiGluedLineAligned V₁ v₁ g g V₂ v₂ b := by
    obtain ⟨h, t, e⟩ := actualCanonicalModuleAtlasLine_baseChangeIso_normalized F₁
      (fun z : Z => NormalizedScalarFrame.standard (S := T) (F₁ (g z)))
    exact ⟨h, t, e⟩
  have aA₀ : ActualZariskiGluedLineAligned U u f₀ f₀ V₀ v₀ a₀ := by
    obtain ⟨h, t, e⟩ := actualCanonicalModuleAtlasLine_baseChangeIso_normalized F
      (fun y : Y₀ => (F (f₀ y)).scalarCompositionNormalized S (T := T))
    exact ⟨h, t, e⟩
  have bA₀ : ActualZariskiGluedLineAligned V₀ v₀ α.hom α.hom V₂ v₂ b₀ := by
    let h := actualCanonicalModuleAtlas_scalarCompositionFrames_open (S := S) (T := T) F
    obtain ⟨t, e⟩ := actualCanonicalModuleAtlasLine_familyIso_aligned α hα D F₂ h
      (actualCanonicalModuleAtlas_scalarCompositionFrames_unit (S := S) (T := T) F)
    exact ⟨h, t, e⟩
  have heq : α.hom ≫ f₀ = g ≫ f :=
    actualAffineScalarPullbackCompIso_fst (S := S) (T := T) p
  have hr : (f₀ ∘ α.hom : Z → X) = (f ∘ g : Z → X) :=
    funext fun z => congrArg (fun w : Z ⟶ X => w z) heq
  exact actualZariskiGluedLine_alignedPasting U u f f V₁ v₁ g g
    f₀ f₀ α.hom α.hom V₀ v₀ V₂ v₂ heq hr aA bA aA₀ bA₀

private theorem choicePastingLeft {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {M K E : C} {A H₀ H : D} (θ : A ≅ P.obj M)
    {b₀ : M ≅ K} {b : M ≅ E} {c : K ≅ E}
    {u₀ : P.obj K ≅ H₀} {u : P.obj E ≅ H} {d : H₀ ≅ H}
    (hb : b₀ ≪≫ c = b) (hu : P.mapIso c ≪≫ u = u₀ ≪≫ d) :
    θ ≪≫ P.mapIso b ≪≫ u = (θ ≪≫ P.mapIso b₀ ≪≫ u₀) ≪≫ d := by
  rw [← hb, P.mapIso_trans, Iso.trans_assoc (P.mapIso b₀), hu]
  simp only [Iso.trans_assoc]

private theorem choicePastingRight {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {M K E : C} {H₀ H : D}
    {b₀ : M ≅ K} {b : M ≅ E} {c : K ≅ E}
    {u₀ : P.obj K ≅ H₀} {u : P.obj E ≅ H} {d : H₀ ≅ H}
    (hb : b₀ ≪≫ c = b) (hu : u₀ ≪≫ d = P.mapIso c ≪≫ u) :
    (P.mapIso b₀ ≪≫ u₀) ≪≫ d = P.mapIso b ≪≫ u := by
  rw [Iso.trans_assoc, hu, ← Iso.trans_assoc, ← P.mapIso_trans, hb]

private abbrev directGround := pullback.snd p (scalarMap R T)

set_option maxHeartbeats 600000 in
-- This applies the source and target choice identities to both sides of the composition law.
/-- The actual canonical scalar comparison is coherent under composition,
independently of the intermediate, direct and iterated choices of affine frames. -/
theorem actualCanonicalModuleAtlasLine_baseChangeIso_comp
    (E : ∀ y : firstTotal (S := S) (p := p),
      ActualRelativeCanonicalModuleFrame (firstGround (S := S) (p := p)) y)
    (D : ∀ y : directTotal (T := T) (p := p),
      ActualRelativeCanonicalModuleFrame (directGround (T := T) (p := p)) y)
    (H : ∀ z : secondTotal (S := S) (T := T) (p := p),
      ActualRelativeCanonicalModuleFrame (secondGround (S := S) (T := T) (p := p)) z) :
    let g := second (S := S) (T := T) (p := p)
    let α := associator (S := S) (T := T) (p := p)
    let hα := actualAffineScalarPullbackCompIso_snd (S := S) (T := T) p
    (actualCanonicalModuleAtlasScalarCompositionPullback (S := S) (T := T) p).app
        (actualCanonicalModuleAtlasLine F) ≪≫
      (Scheme.Modules.pullback g).mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F E) ≪≫
      actualCanonicalModuleAtlasLine_baseChangeIso E H =
    (Scheme.Modules.pullback α.hom).mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F D) ≪≫
      actualCanonicalModuleAtlasLine_familyIso α hα D H := by
  intro g α hα
  let E₀ := actualCanonicalModuleFrame_baseChange (S := S) F
  let H₀ := actualCanonicalModuleFrame_baseChange (S := T) E₀
  let D₀ := actualCanonicalModuleAtlas_scalarCompositionFrames F S (T := T)
  let P := Scheme.Modules.pullback g
  let Q := Scheme.Modules.pullback α.hom
  let θ := (actualCanonicalModuleAtlasScalarCompositionPullback (S := S) (T := T) p).app
    (actualCanonicalModuleAtlasLine F)
  let c := actualCanonicalModuleAtlasLine_choiceIso H₀ H
  let left := θ ≪≫ P.mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F E₀) ≪≫
    actualCanonicalModuleAtlasLine_baseChangeIso E₀ H₀
  let right := Q.mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F D₀) ≪≫
    actualCanonicalModuleAtlasLine_familyIso α hα D₀ H₀
  have hb := actualCanonicalModuleAtlasLine_baseChangeIso_targetChoice F E₀ E
  have hu := (actualCanonicalModuleAtlasLine_baseChangeIso_sourceChoice E₀ E H).trans
    (actualCanonicalModuleAtlasLine_baseChangeIso_targetChoice E₀ H₀ H).symm
  have hb' := actualCanonicalModuleAtlasLine_baseChangeIso_targetChoice F D₀ D
  have hu' := (actualCanonicalModuleAtlasLine_familyIso_targetChoice α hα D₀ H₀ H).trans
    (actualCanonicalModuleAtlasLine_familyIso_sourceChoice α hα D₀ D H).symm
  have h : left = right :=
    actualCanonicalModuleAtlasLine_baseChangeIso_comp_transported (S := S) (T := T) F
  have l : θ ≪≫ P.mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F E) ≪≫
      actualCanonicalModuleAtlasLine_baseChangeIso E H = left ≪≫ c :=
    choicePastingLeft P θ hb hu
  have r : right ≪≫ c =
      Q.mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F D) ≪≫
        actualCanonicalModuleAtlasLine_familyIso α hα D H :=
    choicePastingRight Q hb' hu'
  exact l.trans ((congrArg (· ≪≫ c) h).trans r)

end WP.AlgebraicGeometry.MarkedCurves
