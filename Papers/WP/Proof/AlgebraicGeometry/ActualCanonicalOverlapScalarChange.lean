import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleFrameScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSchemeIso
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalRefinementScalarChange

/-! Convert coefficient compatibility of two actual affine refinements
into equality of the actual transition sections after scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X Y : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of S)}
  {g : Y ⟶ X} (square : IsPullback g q p (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  {W : X.Opens} (hW : IsAffineOpen W) (hV : IsAffineOpen (g ⁻¹ᵁ W))

private abbrev originalSections := Γ(X, W)
private abbrev changedSections := Γ(Y, g ⁻¹ᵁ W)

private abbrev originalGround := actualAffineMapAlgebra (hW.fromSpec ≫ p)
private abbrev changedGround := actualAffineMapAlgebra (hV.fromSpec ≫ q)

private abbrev sectionAlgebra :
    Algebra (originalSections (W := W)) (changedSections (g := g) (W := W)) :=
  (g.app W).hom.toAlgebra

private abbrev originalGroundOnChanged :
    Algebra R (changedSections (g := g) (W := W)) :=
  ((Spec.preimage (hV.fromSpec ≫ q)).hom.comp (algebraMap R S)).toAlgebra

include square in
private theorem overlapGroundSquare :
    IsPushout (Spec.preimage (hW.fromSpec ≫ p)) (CommRingCat.ofHom (algebraMap R S))
      (g.app W) (Spec.preimage (hV.fromSpec ≫ q)) := by
  rw [specPreimage_affineGroundConstants hW, specPreimage_affineGroundConstants hV]
  exact CurveGenus.affine_open_sections_scalar_change_isPushout square W hW

include square in
private theorem originalGroundTower :
    letI := originalGround (p := p) hW
    letI := sectionAlgebra (g := g) (W := W)
    letI := originalGroundOnChanged (R := R) (q := q) hV
    IsScalarTower R (originalSections (W := W)) (changedSections (g := g) (W := W)) := by
  let := originalGround (p := p) hW
  let := sectionAlgebra (g := g) (W := W)
  let := originalGroundOnChanged (R := R) (q := q) hV
  apply IsScalarTower.of_algebraMap_eq'
  exact congrArg CommRingCat.Hom.hom (overlapGroundSquare square hW hV).w.symm

private theorem changedGroundTower :
    letI := changedGround (q := q) hV
    letI := originalGroundOnChanged (R := R) (q := q) hV
    IsScalarTower R S (changedSections (g := g) (W := W)) := by
  let := changedGround (q := q) hV
  let := originalGroundOnChanged (R := R) (q := q) hV
  exact IsScalarTower.of_algebraMap_eq' rfl

include square in
private theorem overlapGroundIsPushout :
    letI := originalGround (p := p) hW
    letI := changedGround (q := q) hV
    letI := sectionAlgebra (g := g) (W := W)
    letI := originalGroundOnChanged (R := R) (q := q) hV
    letI := originalGroundTower square hW hV
    letI := changedGroundTower (R := R) (q := q) hV
    Algebra.IsPushout R S (originalSections (W := W)) (changedSections (g := g) (W := W)) := by
  let := originalGround (p := p) hW
  let := changedGround (q := q) hV
  let := sectionAlgebra (g := g) (W := W)
  let := originalGroundOnChanged (R := R) (q := q) hV
  let := originalGroundTower square hW hV
  let := changedGroundTower (R := R) (q := q) hV
  exact CommRingCat.isPushout_iff_isPushout.mp (overlapGroundSquare square hW hV).flip

variable {x z : X} {x' z' : Y}
  (F : ActualRelativeCanonicalModuleFrame p x) (G : ActualRelativeCanonicalModuleFrame p z)
  (F' : ActualRelativeCanonicalModuleFrame q x') (G' : ActualRelativeCanonicalModuleFrame q z')
  (i : W ≤ F.originalOpen) (j : W ≤ G.originalOpen)
  (i' : g ⁻¹ᵁ W ≤ F'.originalOpen) (j' : g ⁻¹ᵁ W ≤ G'.originalOpen)

/-- The actual required comparison of the two coefficients on the original
affine overlap and its inverse image. -/
abbrev OverlapScalarChangeComparison :=
  letI := originalGround (p := p) hW
  letI := changedGround (q := q) hV
  letI := sectionAlgebra (g := g) (W := W)
  changedSections (g := g) (W := W) ⊗[originalSections (W := W)]
      (F.overlapCanonicalLine hW i).coefficientModule ≃ₗ[changedSections (g := g) (W := W)]
        (F'.overlapCanonicalLine hV i').coefficientModule

include square in
/-- The comparison of relative line coefficients preserves the original
fundamental differential under the actual pullback of the overlap. -/
def overlapScalarChangePreservesFundamental
    (e : OverlapScalarChangeComparison hW hV F F' i i') : Prop :=
  letI := originalGround (p := p) hW
  letI := changedGround (q := q) hV
  letI := sectionAlgebra (g := g) (W := W)
  letI := originalGroundOnChanged (R := R) (q := q) hV
  letI := originalGroundTower square hW hV
  letI := changedGroundTower (R := R) (q := q) hV
  letI := overlapGroundIsPushout square hW hV
  PreservesBaseChangedFundamental (F.overlapCanonicalLine hW i) (F'.overlapCanonicalLine hV i') e

/-- It suffices to check the pulled-back original generators of the
relative differential of the actual affine overlap. -/
theorem overlapScalarChangePreservesFundamental_of_derivatives
    (e : OverlapScalarChangeComparison hW hV F F' i i')
    (h : letI := originalGround (p := p) hW
      letI := changedGround (q := q) hV
      letI := sectionAlgebra (g := g) (W := W)
      ∀ a : Γ(X, W),
        e (1 ⊗ₜ[Γ(X, W)] (F.overlapCanonicalLine hW i).fundamental
              (KaehlerDifferential.D R Γ(X, W) a)) =
          (F'.overlapCanonicalLine hV i').fundamental
            (KaehlerDifferential.D S Γ(Y, g ⁻¹ᵁ W) (g.app W a))) :
    overlapScalarChangePreservesFundamental square hW hV F F' i i' e := by
  let := originalGround (p := p) hW
  let := changedGround (q := q) hV
  let := sectionAlgebra (g := g) (W := W)
  let := originalGroundOnChanged (R := R) (q := q) hV
  let := originalGroundTower square hW hV
  let := changedGroundTower (R := R) (q := q) hV
  let := overlapGroundIsPushout square hW hV
  exact preservesBaseChangedFundamental_of_derivatives h

/-- On an actual affine overlap, pulling back the transition section gives
the new transition if both actual coefficient comparisons preserve the
fundamental map and the transported frame generators. -/
theorem transition_scalarChange
    (eF : OverlapScalarChangeComparison hW hV F F' i i')
    (eG : OverlapScalarChangeComparison hW hV G G' j j')
    (hF : overlapScalarChangePreservesFundamental square hW hV F F' i i' eF)
    (hG : overlapScalarChangePreservesFundamental square hW hV G G' j j' eG)
    (hFrameF : letI := originalGround (p := p) hW
      letI := changedGround (q := q) hV
      letI := sectionAlgebra (g := g) (W := W)
      eF (1 ⊗ₜ[Γ(X, W)] F.overlapCanonicalFrame hW i 1) = F'.overlapCanonicalFrame hV i' 1)
    (hFrameG : letI := originalGround (p := p) hW
      letI := changedGround (q := q) hV
      letI := sectionAlgebra (g := g) (W := W)
      eG (1 ⊗ₜ[Γ(X, W)] G.overlapCanonicalFrame hW j 1) = G'.overlapCanonicalFrame hV j' 1) :
    g.app W (F.transition G hW i j : Γ(X, W)) =
      (F'.transition G' hV i' j' : Γ(Y, g ⁻¹ᵁ W)) := by
  let := originalGround (p := p) hW
  let := changedGround (q := q) hV
  let := sectionAlgebra (g := g) (W := W)
  let := originalGroundOnChanged (R := R) (q := q) hV
  let := originalGroundTower square hW hV
  let := changedGroundTower (R := R) (q := q) hV
  let := overlapGroundIsPushout square hW hV
  rw [F.transition_overlapCoefficient G, F'.transition_overlapCoefficient G']
  exact (compare_scalarBaseChange_coefficient eF eG hF hG
    (F.overlapCanonicalFrame hW i) (G.overlapCanonicalFrame hW j)
    (F'.overlapCanonicalFrame hV i') (G'.overlapCanonicalFrame hV j') hFrameF hFrameG).symm

section TransportedFrame

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private abbrev baseMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private abbrev changedCurve (p : X ⟶ Spec (CommRingCat.of R)) (S : Type)
    [CommRing S] [Algebra R S] := pullback p (baseMap R S)

private abbrev fromChangedCurve (p : X ⟶ Spec (CommRingCat.of R)) (S : Type)
    [CommRing S] [Algebra R S] := pullback.fst p (baseMap R S)

private abbrev changedCurveProjection (p : X ⟶ Spec (CommRingCat.of R)) (S : Type)
    [CommRing S] [Algebra R S] := pullback.snd p (baseMap R S)

variable {y : changedCurve p S}
  (frame : ActualRelativeCanonicalModuleFrame p (fromChangedCurve p S y))

private abbrev scalarRing :=
  letI := frame.ground
  S ⊗[R] frame.ring

variable (line : ActualRelativeAffineCanonicalLine S (scalarRing (S := S) frame))
  (e : letI := frame.ground
    scalarRing (S := S) frame ⊗[frame.ring] frame.line.coefficientModule
      ≃ₗ[scalarRing (S := S) frame] line.coefficientModule)

private abbrev transportedFrame := frame.scalarChange line e

variable (hChange : IsAffineOpen ((fromChangedCurve p S) ⁻¹ᵁ W))
  (hOrig : W ≤ frame.originalOpen)
  (hTarget : (fromChangedCurve p S) ⁻¹ᵁ W ≤ (transportedFrame frame line e).originalOpen)

/-- The map from the actual refined changed open to the old chart agrees
with first mapping to the old refined open. -/
theorem scalarChange_fromAffineOpen :
    letI := frame.ground
    (transportedFrame frame line e).fromAffineOpen hChange hTarget ≫
        Spec.map (CommRingCat.ofHom (algebraMap frame.ring (scalarRing (S := S) frame))) =
      Spec.map ((fromChangedCurve p S).app W) ≫ frame.fromAffineOpen hW hOrig := by
  let := frame.ground
  let g := fromChangedCurve p S
  let t := transportedFrame frame line e
  let a := Spec.map (CommRingCat.ofHom (algebraMap frame.ring (scalarRing (S := S) frame)))
  change t.fromAffineOpen hChange hTarget ≫ a =
    Spec.map (g.app W) ≫ frame.fromAffineOpen hW hOrig
  apply (cancel_mono frame.toOriginal).mp
  have hc : a ≫ frame.toOriginal = t.toOriginal ≫ g :=
    (frame.scalarChangeChart_isPullback (S := S)).w
  rw [Category.assoc, hc, t.fromAffineOpen_comp_assoc, Category.assoc, frame.fromAffineOpen_comp]
  have h := hW.SpecMap_appLE_fromSpec g hChange le_rfl
  have hApp : g.appLE W ((fromChangedCurve p S) ⁻¹ᵁ W) (le_refl _) = g.app W :=
    g.appLE_eq_app
  rw [hApp] at h
  exact h.symm

/-- The transported affine frame, when refined to an actual inverse-image
overlap, has a comparison preserving its fundamental map and its actual generator. -/
theorem scalarChange_overlapComparison
    (he : letI := frame.ground; PreservesBaseChangedFundamental frame.line line e) :
    ∃ comparison : OverlapScalarChangeComparison hW hChange frame
        (transportedFrame frame line e) hOrig hTarget,
      overlapScalarChangePreservesFundamental (IsPullback.of_hasPullback p (baseMap R S))
        hW hChange frame (transportedFrame frame line e) hOrig hTarget comparison ∧
      (letI := originalGround (p := p) hW
       letI := changedGround (q := changedCurveProjection p S) hChange
       letI := sectionAlgebra (g := fromChangedCurve p S) (W := W)
       comparison (1 ⊗ₜ[Γ(X, W)] frame.overlapCanonicalFrame hW hOrig 1) =
         (transportedFrame frame line e).overlapCanonicalFrame hChange hTarget 1) := by
  let g := fromChangedCurve p S
  let q := changedCurveProjection p S
  let target := transportedFrame frame line e
  let actualSquare : IsPullback g q p (baseMap R S) := IsPullback.of_hasPullback p (baseMap R S)
  let := frame.ground
  let := originalGround (p := p) hW
  let := changedGround (q := q) hChange
  let := sectionAlgebra (g := g) (W := W)
  let := originalGroundOnChanged (R := R) (q := q) hChange
  let := originalGroundTower actualSquare hW hChange
  let := changedGroundTower (R := R) (q := q) hChange
  let := overlapGroundIsPushout actualSquare hW hChange
  let A := frame.ring
  let B := scalarRing (S := S) frame
  let T := Γ(X, W)
  let U := Γ(changedCurve p S, g ⁻¹ᵁ W)
  let : Algebra A T := actualAffineMapAlgebra (frame.fromAffineOpen hW hOrig)
  let : Algebra B U := actualAffineMapAlgebra (target.fromAffineOpen hChange hTarget)
  let : IsScalarTower R A T := frame.overlapGroundTower hW hOrig
  let : IsScalarTower S B U := target.overlapGroundTower hChange hTarget
  let : Algebra.Etale A T := frame.overlapEtale hW hOrig
  let : Algebra.Etale B U := target.overlapEtale hChange hTarget
  let : Algebra A U := ((g.app W).hom.comp (algebraMap A T)).toAlgebra
  let : IsScalarTower A T U := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A B U := by
    apply IsScalarTower.of_algebraMap_eq'
    have hl := congrArg Spec.preimage (scalarChange_fromAffineOpen hW frame line e
      hChange hOrig hTarget)
    rw [Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at hl
    exact (congrArg CommRingCat.Hom.hom hl).symm
  let comparison := refineScalarChangeCoefficient (T := T) (U := U) e
  exact ⟨comparison, refineScalarChangeCoefficient_preservesFundamental e he,
    refineScalarChangeCoefficient_frame_one e frame.frame⟩

end TransportedFrame

section RelativeIso

variable (e : Y ≅ X)

/-- A genuine relative isomorphism is cartesian over the identity base. -/
theorem relativeIso_isPullback
    {q : Y ⟶ Spec (CommRingCat.of R)} (h : e.hom ≫ p = q) :
    IsPullback e.hom q p (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (CommRingCat.of R)) := by
    rw [Algebra.algebraMap_self]
    exact Spec.map_id _
  rw [hid]
  exact IsPullback.of_horiz_isIso ⟨by simpa only [Category.comp_id] using h⟩

/-- The coefficient comparison on the actual affine opens under a relative
isomorphism preserves the fundamental and the original frame generator. -/
theorem transportIso_overlapComparison
    {q : Y ⟶ Spec (CommRingCat.of R)} (h : e.hom ≫ p = q) {y : Y}
    (F : ActualRelativeCanonicalModuleFrame p (e.hom y))
    (hV : IsAffineOpen (e.hom ⁻¹ᵁ W)) (i : W ≤ F.originalOpen)
    (i' : e.hom ⁻¹ᵁ W ≤ (F.transportIso e h).originalOpen) :
    ∃ comparison : OverlapScalarChangeComparison hW hV F (F.transportIso e h) i i',
      overlapScalarChangePreservesFundamental (relativeIso_isPullback e h)
        hW hV F (F.transportIso e h) i i' comparison ∧
      (letI := originalGround (p := p) hW
       letI := changedGround (q := q) hV
       letI := sectionAlgebra (g := e.hom) (W := W)
       comparison (1 ⊗ₜ[Γ(X, W)] F.overlapCanonicalFrame hW i 1) =
         (F.transportIso e h).overlapCanonicalFrame hV i' 1) := by
  let g := e.hom
  let F' := F.transportIso e h
  let actualSquare := relativeIso_isPullback e h
  let := F.ground
  let := originalGround (p := p) hW
  let := changedGround (q := q) hV
  let := sectionAlgebra (g := g) (W := W)
  let := originalGroundOnChanged (R := R) (q := q) hV
  let := originalGroundTower actualSquare hW hV
  let := changedGroundTower (R := R) (q := q) hV
  let := overlapGroundIsPushout actualSquare hW hV
  let A := F.ring
  let T := Γ(X, W)
  let U := Γ(Y, g ⁻¹ᵁ W)
  let : Algebra A T := actualAffineMapAlgebra (F.fromAffineOpen hW i)
  let : Algebra A U := actualAffineMapAlgebra (F'.fromAffineOpen hV i')
  let : IsScalarTower R A T := F.overlapGroundTower hW i
  let : IsScalarTower R A U := F'.overlapGroundTower hV i'
  let : Algebra.Etale A T := F.overlapEtale hW i
  let : Algebra.Etale A U := F'.overlapEtale hV i'
  let : IsScalarTower A T U := by
    apply IsScalarTower.of_algebraMap_eq'
    have hl := congrArg Spec.preimage (transportIso_fromAffineOpen_eq e h F hW hV i i')
    rw [Spec.preimage_comp, Spec.preimage_map] at hl
    exact congrArg CommRingCat.Hom.hom hl
  let e₀ := TensorProduct.lid A F.line.coefficientModule
  have he₀ : PreservesBaseChangedFundamental F.line F.line e₀ := by
    apply preservesBaseChangedFundamental_of_derivatives
    intro a
    change (1 : F.ring) • F.line.fundamental (KaehlerDifferential.D R F.ring a) =
      F.line.fundamental (KaehlerDifferential.D R F.ring (algebraMap F.ring F.ring a))
    simp
  have hf : extensionFrame (T := A) F.frame ≪≫ₗ e₀ = F.frame := by
    ext a
    rw [LinearEquiv.trans_apply, extensionFrame_apply]
    change a • F.frame 1 = F.frame a
    simpa only [smul_eq_mul, mul_one] using (F.frame.map_smul a 1).symm
  let comparison := refineScalarChangeCoefficient (T := T) (U := U) e₀
  refine ⟨comparison, refineScalarChangeCoefficient_preservesFundamental e₀ he₀, ?_⟩
  have hh := refineScalarChangeCoefficient_frame_one (T := T) (U := U) e₀ F.frame
  rw [hf] at hh
  exact hh

end RelativeIso
end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame
