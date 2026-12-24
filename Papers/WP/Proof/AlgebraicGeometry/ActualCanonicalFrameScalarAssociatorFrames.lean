import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFrameScalarComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleAtlasBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalScalarRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFrameRecoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSchemeIsoComposition

/-! The actual twice changed affine canonical frame presented over the
direct scalar chart, with its original generator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

open ActualRelativeAffineCanonicalLine

variable {R S T A : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra R A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "A₁" => S ⊗[R] A
local notation "B" => T ⊗[S] (S ⊗[R] A)
local notation "C" => T ⊗[R] A

local notation "β" => scalarCoordinateComposition (R := R) (S := S) (T := T) (A := A)

local instance innerOriginalAlgebra : Algebra A B :=
  ((algebraMap A₁ B).comp (algebraMap A A₁)).toAlgebra

local instance innerOriginalTower : IsScalarTower A A₁ B :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance iteratedToDirectAlgebra : Algebra B C :=
  (β).toRingHom.toAlgebra

local instance iteratedToDirectEtale : Algebra.Etale B C :=
  RingHom.etale_algebraMap.mp (RingHom.Etale.of_bijective (β).bijective)

local instance iteratedToDirectGroundTower : IsScalarTower T B C :=
  IsScalarTower.of_algebraMap_eq (fun t => ((β).commutes t).symm)

local instance iteratedToDirectOriginalTower : IsScalarTower A B C :=
  IsScalarTower.of_algebraMap_eq (fun a => ((β).apply_symm_apply ((1 : T) ⊗ₜ[R] a)).symm)

local instance iteratedOriginalTower : IsScalarTower R A B := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change algebraMap R B r = algebraMap A₁ B (algebraMap A A₁ (algebraMap R A r))
  rw [← IsScalarTower.algebraMap_apply R A A₁, IsScalarTower.algebraMap_apply R S A₁,
    ← IsScalarTower.algebraMap_apply S A₁ B, ← IsScalarTower.algebraMap_apply R S B]

local instance iteratedGroundPushout : Algebra.IsPushout R T A B :=
  Algebra.IsPushout.of_equiv (β).symm rfl

private def scalarCompositionLine (L : ActualRelativeAffineCanonicalLine R A) :
    ActualRelativeAffineCanonicalLine T C :=
  ((L.affineBaseChange S).affineBaseChange T).affineRestriction

private def scalarCompositionCoefficient (L : ActualRelativeAffineCanonicalLine R A) :
    C ⊗[A] L.coefficientModule ≃ₗ[C]
      (scalarCompositionLine (S := S) (T := T) L).coefficientModule :=
  composeScalarChangeCoefficient
    (composeScalarChangeCoefficient (L.affineBaseChangeCoefficient S)
      ((L.affineBaseChange S).affineBaseChangeCoefficient T))
    (((L.affineBaseChange S).affineBaseChange T).affineRestrictionIso).val

private theorem scalarCompositionCoefficient_fundamental
    (L : ActualRelativeAffineCanonicalLine R A) :
    PreservesBaseChangedFundamental L (scalarCompositionLine (S := S) (T := T) L)
      (scalarCompositionCoefficient (S := S) L) :=
  restrictScalarChangeCoefficient_preservesFundamental _
    (composeScalarChangeCoefficient_preservesFundamental _ _
      (L.affineBaseChangeCoefficient_preservesFundamental S)
      ((L.affineBaseChange S).affineBaseChangeCoefficient_preservesFundamental T))

private theorem scalarCompositionCoefficient_frame
    (L : ActualRelativeAffineCanonicalLine R A) (fr : A ≃ₗ[A] L.coefficientModule) :
    let M := L.affineBaseChange S
    let N := M.affineBaseChange T
    let fr₁ := extensionFrame (T := A₁) fr ≪≫ₗ L.affineBaseChangeCoefficient S
    let fr₂ := extensionFrame (T := B) fr₁ ≪≫ₗ M.affineBaseChangeCoefficient T
    extensionFrame (T := C) fr ≪≫ₗ scalarCompositionCoefficient (S := S) (T := T) L =
      extensionFrame (T := C) fr₂ ≪≫ₗ (N.affineRestrictionIso (T := C)).val := by
  intro M N fr₁ fr₂
  let t := (N.affineRestrictionIso (T := C)).val
  let e := L.affineBaseChangeCoefficient S
  let d := M.affineBaseChangeCoefficient T
  have h := composeScalarChangeCoefficient_frame_one
    (composeScalarChangeCoefficient e d) t fr
  have h' := composeScalarChangeCoefficient_frame_one e d fr
  change _ = t (1 ⊗ₜ[B] (extensionFrame (T := B) fr ≪≫ₗ
    composeScalarChangeCoefficient e d) 1) at h
  rw [show (extensionFrame (T := B) fr ≪≫ₗ
    composeScalarChangeCoefficient e d) 1 = fr₂ 1 from h'] at h
  let q := extensionFrame (T := C) fr ≪≫ₗ scalarCompositionCoefficient (S := S) (T := T) L
  let q' := extensionFrame (T := C) fr₂ ≪≫ₗ t
  change q 1 = q' 1 at h
  change q = q'
  apply LinearEquiv.ext
  intro c
  calc
    q c = c • q 1 := by simpa only [smul_eq_mul, mul_one] using q.map_smul c 1
    _ = c • q' 1 := congrArg (c • ·) h
    _ = q' c := by simpa only [smul_eq_mul, mul_one] using (q'.map_smul c 1).symm

variable {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}

/-- The iterated normalized presentation, written on the direct affine
scalar chart by the actual algebra isomorphism of the two chart rings. -/
def scalarCompositionNormalized (S : Type) [CommRing S] [Algebra R S] [Algebra S T]
    [IsScalarTower R S T] {x : X} (F : ActualRelativeCanonicalModuleFrame p x) :
    NormalizedScalarFrame (S := T) F :=
  letI := F.ground
  ⟨scalarCompositionLine (S := S) (T := T) F.line,
    scalarCompositionCoefficient (S := S) (T := T) F.line,
    scalarCompositionCoefficient_fundamental (S := S) (T := T) F.line⟩

section ActualFrame

variable {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}

private abbrev scalarMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private abbrev first := pullback.fst p (scalarMap R S)
private abbrev second := pullback.fst (pullback.snd p (scalarMap R S)) (scalarMap S T)
private abbrev direct := pullback.fst p (scalarMap R T)
private abbrev double := pullback (pullback.snd p (scalarMap R S)) (scalarMap S T)
private abbrev associator := actualAffineScalarPullbackCompIso (S := S) (T := T) p

private theorem direct_point (z : double (S := S) (T := T) (p := p)) :
    direct (T := T) (p := p) ((associator (S := S) (T := T) (p := p)).hom z) =
      first (S := S) (p := p) (second (S := S) (T := T) (p := p) z) :=
  congrArg (fun k : double (S := S) (T := T) (p := p) ⟶ X => k z)
    (actualAffineScalarPullbackCompIso_fst (S := S) (T := T) p)

private def atPoint {x y : X} (F : ActualRelativeCanonicalModuleFrame p x) (h : y = x) :
    ActualRelativeCanonicalModuleFrame p y :=
  { F with point := h.symm ▸ F.point }

private theorem atPoint_atlas (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
    {x y : X} (h : y = x) : (F x).atPoint h = F y := by
  cases h
  rfl

variable {z : double (S := S) (T := T) (p := p)}
  (F : ActualRelativeCanonicalModuleFrame p
    (first (S := S) (p := p) (second (S := S) (T := T) (p := p) z)))

private def onceChanged :
    ActualRelativeCanonicalModuleFrame (pullback.snd p (scalarMap R S))
      (second (S := S) (T := T) (p := p) z) :=
  letI := F.ground
  F.scalarChange (F.line.affineBaseChange S) (F.line.affineBaseChangeCoefficient S)

private def twiceChanged :
    ActualRelativeCanonicalModuleFrame
      (pullback.snd (pullback.snd p (scalarMap R S)) (scalarMap S T)) z :=
  let F₁ := F.onceChanged
  letI := F₁.ground
  F₁.scalarChange (F₁.line.affineBaseChange T) (F₁.line.affineBaseChangeCoefficient T)

private def directChanged :
    ActualRelativeCanonicalModuleFrame
      (pullback.snd (pullback.snd p (scalarMap R S)) (scalarMap S T)) z :=
  let F₀ := F.atPoint (direct_point (S := S) (T := T) z)
  let G := (F₀.scalarCompositionNormalized S (T := T)).changedFrame
  G.transportIso (associator (S := S) (T := T) (p := p))
    (actualAffineScalarPullbackCompIso_snd (S := S) (T := T) p)

private theorem directChanged_chart :
    letI := F.ground
    let coord := scalarCoordinateComposition (R := R) (S := S) (T := T) (A := F.ring)
    F.directChanged.toOriginal =
      F.twiceChanged.coordinateMap coord ≫ F.twiceChanged.toOriginal := by
  let := F.ground
  intro coord
  let α := associator (S := S) (T := T) (p := p)
  change F.scalarChangeChart (S := T) ≫ α.inv =
    Spec.map coord.toCommRingCatIso.hom ≫ (F.onceChanged).scalarChangeChart (S := T)
  have h : F.onceChanged.scalarChangeChart (S := T) ≫ α.hom =
      Spec.map coord.symm.toCommRingCatIso.hom ≫ F.scalarChangeChart (S := T) :=
    F.scalarChangeChart_comp (S := S) (T := T)
  apply (cancel_mono α.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h]
  change _ = Spec.map coord.toCommRingCatIso.hom ≫
    Spec.map coord.symm.toCommRingCatIso.hom ≫ F.scalarChangeChart (S := T)
  rw [← Category.assoc, ← Spec.map_comp]
  let E := coord.toCommRingCatIso
  change _ = Spec.map (E.inv ≫ E.hom) ≫ F.scalarChangeChart (S := T)
  rw [E.inv_hom_id, Spec.map_id, Category.id_comp]

private theorem directChanged_recoordinate :
    letI := F.ground
    let coord := scalarCoordinateComposition (R := R) (S := S) (T := T) (A := F.ring)
    F.directChanged =
      F.twiceChanged.recoordinate coord F.directChanged.toOriginal F.directChanged_chart := by
  let := F.ground
  intro coord
  have hf := scalarCompositionCoefficient_frame (S := S) (T := T) F.line F.frame
  let G := F.directChanged
  let := G.ground
  exact congrArg (fun f : G.ring ≃ₗ[G.ring] G.line.coefficientModule =>
    { G with frame := f }) hf

private theorem directChanged_open :
    F.directChanged.originalOpen = F.twiceChanged.originalOpen := by
  let := F.ground
  let coord := scalarCoordinateComposition (R := R) (S := S) (T := T) (A := F.ring)
  let b := F.twiceChanged.coordinateMap coord
  ext x
  change x ∈ Set.range F.directChanged.toOriginal ↔ x ∈ Set.range F.twiceChanged.toOriginal
  rw [F.directChanged_chart]
  change x ∈ Set.range (b ≫ F.twiceChanged.toOriginal) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨b a, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨inv b a, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]
    exact ha

private theorem directChanged_unit {W : (double (S := S) (T := T) (p := p)).Opens}
    (hW : IsAffineOpen W)
    (i : W ≤ F.directChanged.originalOpen) (j : W ≤ F.twiceChanged.originalOpen) :
    F.directChanged.transition F.twiceChanged hW i j = 1 := by
  let G := F.directChanged
  let H := F.twiceChanged
  let := F.ground
  let coord := scalarCoordinateComposition (R := R) (S := S) (T := T) (A := F.ring)
  have h : H.transition G hW j i = 1 := by
    change H.transition F.directChanged hW j i = 1
    revert i
    rw [F.directChanged_recoordinate]
    intro i
    exact H.recoordinate_transition_one coord G.toOriginal F.directChanged_chart hW j i
  have h₀ := H.transition_trans G H hW j i j
  rw [h, one_mul, H.transition_refl] at h₀
  exact h₀

end ActualFrame

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualRelativeCanonicalModuleFrame

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  [Algebra S T] [Algebra R T] [IsScalarTower R S T] {X : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)}

private abbrev directTotal := pullback p (scalarMap R T)
private abbrev directGround := pullback.snd p (scalarMap R T)
private abbrev firstTotal := pullback p (scalarMap R S)
private abbrev firstGround := pullback.snd p (scalarMap R S)
private abbrev secondGround := pullback.snd (firstGround (S := S) (p := p)) (scalarMap S T)

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)

/-- The actual direct atlas obtained from the normalized iterated
coefficient modules expressed in the direct tensor coordinates. -/
def actualCanonicalModuleAtlas_scalarCompositionFrames
    (S : Type) [CommRing S] [Algebra R S] [Algebra S T] [IsScalarTower R S T]
    (y : directTotal (T := T) (p := p)) :
    ActualRelativeCanonicalModuleFrame (directGround (T := T) (p := p)) y :=
  ((F (direct (p := p) (T := T) y)).scalarCompositionNormalized S (T := T)).changedFrame

private theorem directFrameAtPoint (z : double (S := S) (T := T) (p := p)) :
    actualCanonicalModuleAtlas_transportIsoFrames
      (associator (S := S) (T := T) (p := p))
      (actualAffineScalarPullbackCompIso_snd (S := S) (T := T) p)
      (actualCanonicalModuleAtlas_scalarCompositionFrames F S (T := T)) z =
      (F (first (p := p) (S := S) (second (p := p) (S := S) (T := T) z))).directChanged := by
  let α := associator (S := S) (T := T) (p := p)
  let hα := actualAffineScalarPullbackCompIso_snd (S := S) (T := T) p
  let y := α.hom z
  have h := atPoint_atlas F (direct_point (S := S) (T := T) z)
  exact congrArg (fun G : ActualRelativeCanonicalModuleFrame p (direct (T := T) (p := p) y) =>
    (G.scalarCompositionNormalized S (T := T)).changedFrame.transportIso α hα) h.symm

private abbrev twiceAtlas :=
  actualCanonicalModuleFrame_baseChange (S := T) (actualCanonicalModuleFrame_baseChange (S := S) F)

/-- Under the actual associator the direct normalized frame and its
iterated presentation have the same original affine open. -/
theorem actualCanonicalModuleAtlas_scalarCompositionFrames_open
    (z : double (S := S) (T := T) (p := p)) :
    (associator (S := S) (T := T) (p := p)).hom ⁻¹ᵁ
      (actualCanonicalModuleAtlas_scalarCompositionFrames F S (T := T)
        ((associator (S := S) (T := T) (p := p)).hom z)).originalOpen =
      (twiceAtlas (S := S) (T := T) F z).originalOpen := by
  let D := actualCanonicalModuleAtlas_scalarCompositionFrames F S (T := T)
  let α := associator (S := S) (T := T) (p := p)
  let hα := actualAffineScalarPullbackCompIso_snd (S := S) (T := T) p
  have h : α.hom ⁻¹ᵁ (D (α.hom z)).originalOpen =
      (actualCanonicalModuleAtlas_transportIsoFrames α hα D z).originalOpen :=
    ((D (α.hom z)).transportIso_originalOpen α hα).symm
  rw [directFrameAtPoint (S := S) (T := T) F z] at h
  let Fz := F (first (S := S) (p := p) (second (S := S) (T := T) (p := p) z))
  exact h.trans Fz.directChanged_open

/-- The iterated frame and the direct normalized frame, transported by
the actual associator, have transition coefficient one on every affine subopen. -/
theorem actualCanonicalModuleAtlas_scalarCompositionFrames_unit
    (z : double (S := S) (T := T) (p := p))
    {W : (double (S := S) (T := T) (p := p)).Opens} (hW : IsAffineOpen W) :
    let D := actualCanonicalModuleAtlas_scalarCompositionFrames F S (T := T)
    let α := associator (S := S) (T := T) (p := p)
    let hα := actualAffineScalarPullbackCompIso_snd (S := S) (T := T) p
    let G := actualCanonicalModuleAtlas_transportIsoFrames α hα D z
    let H := twiceAtlas (S := S) (T := T) F z
    ∀ (i : W ≤ G.originalOpen) (j : W ≤ H.originalOpen), G.transition H hW i j = 1 := by
  intro D α hα G H
  change ∀ (i : W ≤ (actualCanonicalModuleAtlas_transportIsoFrames α hα D z).originalOpen)
    (j : W ≤ H.originalOpen),
    (actualCanonicalModuleAtlas_transportIsoFrames α hα D z).transition H hW i j = 1
  rw [directFrameAtPoint (S := S) (T := T) F z]
  exact (F (first (S := S) (p := p) (second (S := S) (T := T) (p := p) z))).directChanged_unit hW

variable [X.IsSeparated]

private theorem scalarChangeSeparated {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{0}} [X.IsSeparated] (p : X ⟶ Spec (CommRingCat.of R)) :
    (pullback p (scalarMap R S)).IsSeparated := by
  constructor
  rw [← terminal.comp_from (pullback.snd p (scalarMap R S))]
  infer_instance

attribute [local instance] scalarChangeSeparated

/-- The original module pullback identifies the direct and twice
changed total-scheme projections under their actual associator. -/
def actualCanonicalModuleAtlasScalarCompositionPullback (p : X ⟶ Spec (CommRingCat.of R)) :=
  Scheme.Modules.pullbackComp (associator (S := S) (T := T) (p := p)).hom
      (direct (T := T) (p := p)) ≪≫
    Scheme.Modules.pullbackCongr (actualAffineScalarPullbackCompIso_fst (S := S) (T := T) p) ≪≫
    (Scheme.Modules.pullbackComp (second (S := S) (T := T) (p := p))
      (first (S := S) (p := p))).symm

end WP.AlgebraicGeometry.MarkedCurves
