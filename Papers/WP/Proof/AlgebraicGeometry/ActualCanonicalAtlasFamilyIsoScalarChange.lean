import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFrameFamilyIsoScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiGluedLineAlignedPasting
import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport

/-! Naturality of the actual canonical sheaf comparison under an
isomorphism of affine-based relative curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualRelativeCanonicalModuleFrame

private abbrev scalarMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private theorem changedSeparated {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{0}} [X.IsSeparated] (p : X ⟶ Spec (CommRingCat.of R)) :
    (pullback p (scalarMap R S)).IsSeparated := by
  constructor
  rw [← terminal.comp_from (pullback.snd p (scalarMap R S))]
  infer_instance

attribute [local instance] changedSeparated

private abbrev chartOpens {R : Type} [CommRing R] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of R)}
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (x : X) := (F x).originalOpen

private theorem familyIsoAligned {R : Type} [CommRing R] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] {p : X ⟶ Spec (CommRingCat.of R)}
    {q : Y ⟶ Spec (CommRingCat.of R)}
    (e : Y ≅ X) (he : e.hom ≫ p = q) (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) :
    let G := actualCanonicalModuleAtlas_transportIsoFrames e he F
    ActualZariskiGluedLineAligned (chartOpens F) (actualCanonicalModuleIndexedTransition F)
      e.hom e.hom (chartOpens G) (actualCanonicalModuleIndexedTransition G)
      (actualCanonicalModuleAtlasLine_familyIso e he F G) := by
  intro G
  have h (y : Y) : e.hom ⁻¹ᵁ chartOpens F (e.hom y) = chartOpens G y :=
    ((F (e.hom y)).transportIso_originalOpen e he).symm
  obtain ⟨t, m⟩ := actualCanonicalModuleAtlasLine_familyIso_aligned e he F G h
    (fun y _ hW i _ => (G y).transition_refl hW i)
  exact ⟨h, t, m⟩

private theorem scalarChangeAligned {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{0}} [X.IsSeparated] {p : X ⟶ Spec (CommRingCat.of R)}
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) :
    let g := pullback.fst p (scalarMap R S)
    let G := actualCanonicalModuleFrame_baseChange (S := S) F
    ActualZariskiGluedLineAligned (chartOpens F) (actualCanonicalModuleIndexedTransition F)
      g g (chartOpens G) (actualCanonicalModuleIndexedTransition G)
      (actualCanonicalModuleAtlasLine_baseChangeIso F G) := by
  intro g G
  obtain ⟨h, t, m⟩ := actualCanonicalModuleAtlasLine_baseChangeIso_normalized F
    (fun y => NormalizedScalarFrame.standard (S := S) (F (g y)))
  exact ⟨h, t, m⟩

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme.{0}}
  [X.IsSeparated] [Y.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}

private abbrev changed (p : X ⟶ Spec (CommRingCat.of R)) := pullback p (scalarMap R S)
private abbrev old (p : X ⟶ Spec (CommRingCat.of R)) := pullback.fst p (scalarMap R S)
private abbrev base (p : X ⟶ Spec (CommRingCat.of R)) := pullback.snd p (scalarMap R S)

variable (e : Y ≅ X) (he : e.hom ≫ p = q)
  (e' : changed (S := S) q ≅ changed (S := S) p)
  (he' : e'.hom ≫ base (S := S) p = base (S := S) q)
  (ha : e'.hom ≫ old (S := S) p = old (S := S) q ≫ e.hom)
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)

set_option maxHeartbeats 700000 in
-- The two paths are aligned on the same actual transported frame atlas.
/-- The actual canonical isomorphisms of the four transported affine
frame atlases agree around the Cartesian square. -/
theorem actualCanonicalModuleAtlasLine_familyIso_baseChange_transported :
    let E := actualCanonicalModuleAtlas_transportIsoFrames e he F
    let D := actualCanonicalModuleFrame_baseChange (S := S) F
    let H := actualCanonicalModuleFrame_baseChange (S := S) E
    (inverseImagePathIso e.hom (old (S := S) q) (old (S := S) p) e'.hom ha).app
        (actualCanonicalModuleAtlasLine F) ≪≫
      (Scheme.Modules.pullback (old (S := S) q)).mapIso
        (actualCanonicalModuleAtlasLine_familyIso e he F E) ≪≫
      actualCanonicalModuleAtlasLine_baseChangeIso E H =
    (Scheme.Modules.pullback e'.hom).mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F D) ≪≫
      actualCanonicalModuleAtlasLine_familyIso e' he' D H := by
  intro E D H
  let g := old (S := S) q
  let f := old (S := S) p
  have hH : H = actualCanonicalModuleAtlas_transportIsoFrames e' he' D :=
    actualCanonicalModuleFrame_baseChange_transportIso e he e' he' ha F
  have hr : (f ∘ e'.hom : changed (S := S) q → X) = (e.hom ∘ g : changed (S := S) q → X) :=
    funext fun z => congrArg (fun w : changed (S := S) q ⟶ X => w z) ha
  have a := familyIsoAligned e he F
  have b := scalarChangeAligned (S := S) E
  have c := scalarChangeAligned (S := S) F
  have d : ActualZariskiGluedLineAligned (chartOpens D) (actualCanonicalModuleIndexedTransition D)
      e'.hom e'.hom (chartOpens H) (actualCanonicalModuleIndexedTransition H)
      (actualCanonicalModuleAtlasLine_familyIso e' he' D H) := by
    rw [hH]
    exact familyIsoAligned e' he' D
  exact actualZariskiGluedLine_alignedPasting
    (chartOpens F) (actualCanonicalModuleIndexedTransition F)
    e.hom e.hom (chartOpens E) (actualCanonicalModuleIndexedTransition E) g g f f e'.hom e'.hom
    (chartOpens D) (actualCanonicalModuleIndexedTransition D)
    (chartOpens H) (actualCanonicalModuleIndexedTransition H) ha hr a b c d

private theorem appendChoiceLeft {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {M K E : C} {A H₀ H : D} (θ : A ≅ P.obj M)
    {b₀ : M ≅ K} {b : M ≅ E} {c : K ≅ E}
    {u₀ : P.obj K ≅ H₀} {u : P.obj E ≅ H} {d : H₀ ≅ H}
    (hb : b₀ ≪≫ c = b) (hu : P.mapIso c ≪≫ u = u₀ ≪≫ d) :
    θ ≪≫ P.mapIso b ≪≫ u = (θ ≪≫ P.mapIso b₀ ≪≫ u₀) ≪≫ d := by
  rw [← hb, P.mapIso_trans, Iso.trans_assoc (P.mapIso b₀), hu]
  simp only [Iso.trans_assoc]

private theorem appendChoiceRight {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {M K E : C} {H₀ H : D}
    {b₀ : M ≅ K} {b : M ≅ E} {c : K ≅ E}
    {u₀ : P.obj K ≅ H₀} {u : P.obj E ≅ H} {d : H₀ ≅ H}
    (hb : b₀ ≪≫ c = b) (hu : u₀ ≪≫ d = P.mapIso c ≪≫ u) :
    (P.mapIso b₀ ≪≫ u₀) ≪≫ d = P.mapIso b ≪≫ u := by
  rw [Iso.trans_assoc, hu, ← Iso.trans_assoc, ← P.mapIso_trans, hb]

set_option maxHeartbeats 600000 in
-- Transport the three chosen atlases independently from the four aligned comparisons.
/-- The original canonical sheaf comparisons commute around an actual
Cartesian relative family isomorphism for arbitrary affine frame atlases. -/
theorem actualCanonicalModuleAtlasLine_familyIso_baseChange
    (E : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)
    (D : ∀ y : changed (S := S) p, ActualRelativeCanonicalModuleFrame (base (S := S) p) y)
    (H : ∀ z : changed (S := S) q, ActualRelativeCanonicalModuleFrame (base (S := S) q) z) :
    (inverseImagePathIso e.hom (old (S := S) q) (old (S := S) p) e'.hom ha).app
        (actualCanonicalModuleAtlasLine F) ≪≫
      (Scheme.Modules.pullback (old (S := S) q)).mapIso
        (actualCanonicalModuleAtlasLine_familyIso e he F E) ≪≫
      actualCanonicalModuleAtlasLine_baseChangeIso E H =
    (Scheme.Modules.pullback e'.hom).mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F D) ≪≫
      actualCanonicalModuleAtlasLine_familyIso e' he' D H := by
  let E₀ := actualCanonicalModuleAtlas_transportIsoFrames e he F
  let D₀ := actualCanonicalModuleFrame_baseChange (S := S) F
  let H₀ := actualCanonicalModuleFrame_baseChange (S := S) E₀
  let P := Scheme.Modules.pullback (old (S := S) q)
  let Q := Scheme.Modules.pullback e'.hom
  let θ := (inverseImagePathIso e.hom (old (S := S) q) (old (S := S) p) e'.hom ha).app
    (actualCanonicalModuleAtlasLine F)
  let c := actualCanonicalModuleAtlasLine_choiceIso H₀ H
  let left := θ ≪≫ P.mapIso (actualCanonicalModuleAtlasLine_familyIso e he F E₀) ≪≫
    actualCanonicalModuleAtlasLine_baseChangeIso E₀ H₀
  let right := Q.mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F D₀) ≪≫
    actualCanonicalModuleAtlasLine_familyIso e' he' D₀ H₀
  have hb := actualCanonicalModuleAtlasLine_familyIso_targetChoice e he F E₀ E
  have hu := (actualCanonicalModuleAtlasLine_baseChangeIso_sourceChoice E₀ E H).trans
    (actualCanonicalModuleAtlasLine_baseChangeIso_targetChoice E₀ H₀ H).symm
  have hb' := actualCanonicalModuleAtlasLine_baseChangeIso_targetChoice F D₀ D
  have hu' := (actualCanonicalModuleAtlasLine_familyIso_targetChoice e' he' D₀ H₀ H).trans
    (actualCanonicalModuleAtlasLine_familyIso_sourceChoice e' he' D₀ D H).symm
  have h : left = right :=
    actualCanonicalModuleAtlasLine_familyIso_baseChange_transported e he e' he' ha F
  have l : θ ≪≫ P.mapIso (actualCanonicalModuleAtlasLine_familyIso e he F E) ≪≫
      actualCanonicalModuleAtlasLine_baseChangeIso E H = left ≪≫ c :=
    appendChoiceLeft P θ hb hu
  have r : right ≪≫ c =
      Q.mapIso (actualCanonicalModuleAtlasLine_baseChangeIso F D) ≪≫
        actualCanonicalModuleAtlasLine_familyIso e' he' D H :=
    appendChoiceRight Q hb' hu'
  exact l.trans ((congrArg (· ≪≫ c) h).trans r)

end WP.AlgebraicGeometry.MarkedCurves
