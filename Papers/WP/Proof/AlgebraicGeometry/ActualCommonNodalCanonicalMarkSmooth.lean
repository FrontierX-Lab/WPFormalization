import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCanonicalMarkSmoothLift
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMarkFlatIdentify
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIdealCanonicalLine
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatAffineCanonicalMarkComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionAugmentation

/-! Smoothness of the actual global canonical marking on a common marked nodal chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualCommonCanonicalMarkOriginalRing {B : Type} [CommRing B] (u w : B) :
    CommRing (OriginalRing u w) := inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

/-- Both genuine Cartesian contractions and the lifted canonical marking,
over the same original coefficient base of the standard marked node. -/
structure ActualCommonNodalMarkedProjComparison {X Y E : Scheme.{0}}
    (c : E ⟶ X) (f : X ⟶ Y) (mark : Y ⟶ E) {B : Type} [CommRing B] (u w : B)
    (v : Spec (CommRingCat.of B) ⟶ Y) where
  [baseEtale : Etale v]
  A : Scheme.{0}
  old : A ⟶ X
  [oldEtale : Etale old]
  node : A ⟶ Spec (CommRingCat.of (OriginalRing u w))
  [nodeEtale : Etale node]
  coefficient : A ⟶ Spec (CommRingCat.of B)
  sectionOnChart : Spec (CommRingCat.of B) ⟶ A
  old_over : old ≫ f = coefficient ≫ v
  node_over : node ≫ relativeAffineNodeProjection (u * w) = coefficient
  section_over : sectionOnChart ≫ coefficient = 𝟙 _
  node_section : sectionOnChart ≫ node = Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom)
  Q : Scheme.{0}
  left : Q ⟶ E
  [leftEtale : Etale left]
  right : Q ⟶ intrinsicSymmetricProj (OriginalRing u w) (Module.Dual (OriginalRing u w) (MarkedNodeIdeal u w))
  [rightEtale : Etale right]
  ground : Q ⟶ A
  left_cartesian : IsPullback left ground c old
  right_cartesian : IsPullback right ground
    (intrinsicSymmetricProj_toBase (OriginalRing u w) (Module.Dual (OriginalRing u w) (MarkedNodeIdeal u w))) node
  liftMark : Spec (CommRingCat.of B) ⟶ Q
  lift_ground : liftMark ≫ ground = sectionOnChart
  left_mark : liftMark ≫ left = v ≫ mark
  right_mark : liftMark ≫ right = markedNodeIntrinsicProjCanonicalMark u w

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [X.IsSeparated]
  (f : X ⟶ Y) (σ : Y ⟶ X) [IsClosedImmersion σ] (U : X.affineOpens)

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev R := Γ(Y, W σ U)
private abbrev I := σ.ker.ideal U
private abbrev WW := U.property.preimage σ
private abbrev q := actualIdealDualRelativeProj_toBase σ.ker ≫ f

omit [IsLocallyNoetherian Y] in
/-- The two original marked augmentations yield the same literal marked
section on both actual Cartesian projective restrictions. -/
theorem actualCommonNodalCanonicalMark_comparison
    (hU : U.val ≤ f ⁻¹ᵁ (W σ U))
    (mark : Y ⟶ actualIdealDualRelativeProj σ.ker)
    (e : IdealDualCoefficientCokernel (I σ U) ≃ₗ[A U ⧸ I σ U] A U ⧸ I σ U)
    (hMark : (W σ U).ι ≫ mark =
      actualClosedMarkToAffineProj σ U e ≫ colimit.ι (actualAffineIdealDualProjDiagram σ.ker) U)
    {B T : Type} [CommRing B] [IsNoetherianRing B] [CommRing T] [Algebra B T] (u w : B)
    (ρ : R σ U →+* B) (hρ : ρ.Etale)
    (α : A U →+* T) (hα : α.Etale)
    (β : OriginalRing u w →ₐ[B] T) (hβ : β.toRingHom.Etale)
    (δ : T →ₐ[B] B)
    (hGround : α.comp (f.appLE (W σ U) U.val hU).hom = (algebraMap B T).comp ρ)
    (hRead : δ.toRingHom.comp α = ρ.comp (σ.app U.val).hom)
    (hJ : (I σ U).map α = (MarkedNodeIdeal u w).map β.toRingHom)
    (hDelta : δ.comp β = originalMark u w)
    (hKer : RingHom.ker δ.toRingHom = (MarkedNodeIdeal u w).map β.toRingHom)
    : Nonempty (ActualCommonNodalMarkedProjComparison (actualIdealDualRelativeProj_toBase σ.ker)
      f mark u w (Spec.map (CommRingCat.ofHom ρ) ≫ (WW σ U).fromSpec)) := by
  let N := OriginalRing u w
  let M := MarkedNodeIdeal u w
  let J := M.map β.toRingHom
  let : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  let : IsNoetherianRing N := Algebra.FiniteType.isNoetherianRing B N
  let : Module.FinitePresentation (A U) (I σ U) := Module.finitePresentation_of_finite _ _
  let : Module.FinitePresentation N M := Module.finitePresentation_of_finite _ _
  let : Algebra (A U) T := α.toAlgebra
  let : Algebra N T := β.toRingHom.toAlgebra
  let : Algebra.Etale (A U) T := hα
  let : Algebra.Etale N T := hβ
  let k := intrinsicSymmetricProj_toBase T (Module.Dual T J)
  let a := idealDualFlatProjRestrictionOfEq (I σ U) J hJ
  let b := idealDualFlatProjRestrictionOfEq M J rfl
  let n := colimit.ι (actualAffineIdealDualProjDiagram σ.ker) U
  let v := Spec.map (CommRingCat.ofHom ρ) ≫ (WW σ U).fromSpec
  let aSpec := Spec.map (CommRingCat.ofHom α)
  let bSpec := Spec.map (CommRingCat.ofHom β.toRingHom)
  let vSpec := Spec.map (CommRingCat.ofHom ρ)
  let pSpec := Spec.map (CommRingCat.ofHom (algebraMap B T))
  have ha := idealDualFlatProjRestrictionOfEq_isPullback (I σ U) J hJ
  have hb := idealDualFlatProjRestrictionOfEq_isPullback M J rfl
  let : Etale aSpec := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hα
  let : Etale bSpec := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hβ
  let : Etale vSpec := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hρ
  let : Etale a := MorphismProperty.of_isPullback (P := @Etale) ha.flip (inferInstanceAs (Etale aSpec))
  let : Etale b := MorphismProperty.of_isPullback (P := @Etale) hb.flip (inferInstanceAs (Etale bSpec))
  let : Etale (a ≫ n) := inferInstance
  let : Etale v := inferInstance
  have haGround : (aSpec ≫ U.property.fromSpec) ≫ f = pSpec ≫ v := by
    have hU₀ := (WW σ U).SpecMap_appLE_fromSpec f U.property hU
    rw [Category.assoc, ← hU₀, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (α.comp (f.appLE (W σ U) U.val hU).hom)) ≫ (WW σ U).fromSpec = _
    rw [hGround]
    change Spec.map (CommRingCat.ofHom ρ ≫ CommRingCat.ofHom (algebraMap B T)) ≫ (WW σ U).fromSpec = _
    rw [Spec.map_comp, Category.assoc]
  have hbGround : bSpec ≫ relativeAffineNodeProjection (u * w) = pSpec := by
    change Spec.map (CommRingCat.ofHom β.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B N)) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext β.commutes))
  let eT := idealDualCanonicalLineFlatOfEq (I σ U) J hJ e
  let hδ : J ≤ RingHom.ker δ.toRingHom := hKer.ge
  let zMap := Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift J δ.toRingHom hδ)) ≫ idealDualCanonicalMark J eT
  have hNode : zMap ≫ b = markedNodeIntrinsicProjCanonicalMark u w := by
    rw [show zMap ≫ b = _ from idealDualCanonicalMark_flatRestrictionOfEq M J rfl δ.toRingHom hδ
        (markedNodeIdealCanonicalLine u w) eT, markedNodeCanonicalIdealProjMark_agrees]
    apply congrArg (fun g => g ≫ idealDualCanonicalMark M (markedNodeIdealCanonicalLine u w))
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    change δ (β s) = markedNodeIdealMarkRingEquiv u w (Ideal.Quotient.mk (MarkedNodeIdeal u w) s)
    rw [markedNodeIdealMarkRingEquiv_mk]
    exact AlgHom.congr_fun hDelta s
  have hOld : zMap ≫ a =
      actualAffineMarkGroundLift σ U ρ ≫ actualClosedMarkToAffineProj σ U e := by
    rw [show zMap ≫ a = _ from idealDualCanonicalMark_flatRestrictionOfEq (I σ U) J hJ δ.toRingHom hδ e eT]
    change _ = actualAffineMarkGroundLift σ U ρ ≫
      (actualClosedMarkAffineQuotientIso σ U).hom ≫ idealDualCanonicalMark (I σ U) e
    rw [← Category.assoc]
    apply congrArg (fun g => g ≫ idealDualCanonicalMark (I σ U) e)
    change _ = (vSpec ≫ (WW σ U).isoSpec.inv) ≫ (WW σ U).isoSpec.hom ≫
      Spec.map (actualClosedMarkAffineQuotient σ U).toCommRingCatIso.hom
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    change δ (α s) = ρ (actualClosedMarkAffineQuotient σ U (Ideal.Quotient.mk (I σ U) s))
    rw [actualClosedMarkAffineQuotient_mk]
    exact RingHom.congr_fun hRead s
  have hLocal : zMap ≫ a ≫ n = v ≫ mark := by
    rw [← Category.assoc, hOld, Category.assoc, ← hMark, ← Category.assoc]
    rfl
  let τ := Spec.map (CommRingCat.ofHom δ.toRingHom)
  have hGroundMark : zMap ≫ k = τ := by
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift J δ.toRingHom hδ)) ≫
      idealDualCanonicalMark J eT) ≫ intrinsicSymmetricProj_toBase T (Module.Dual T J) = _
    rw [Category.assoc, idealDualCanonicalMark_over, ← Spec.map_comp]
    rfl
  have hNodeMark : τ ≫ bSpec = Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom) := by
    change Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ Spec.map (CommRingCat.ofHom β.toRingHom) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun r : N →ₐ[B] B => Spec.map (CommRingCat.ofHom r.toRingHom)) hDelta
  have hSec : τ ≫ pSpec = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom δ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B T)) = _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext δ.commutes))
  let : Etale (aSpec ≫ U.property.fromSpec) := inferInstance
  exact ⟨{
    A := Spec (CommRingCat.of T)
    old := aSpec ≫ U.property.fromSpec
    node := bSpec
    coefficient := pSpec
    sectionOnChart := τ
    old_over := haGround
    node_over := hbGround
    section_over := hSec
    node_section := hNodeMark
    Q := intrinsicSymmetricProj T (Module.Dual T J)
    left := a ≫ n
    right := b
    ground := k
    left_cartesian := ha.paste_horiz (actualIdealDualRelativeProj_chart_isPullback σ.ker U)
    right_cartesian := hb
    liftMark := zMap
    lift_ground := hGroundMark
    left_mark := hLocal
    right_mark := hNode }⟩

/-- A comparison which retains the two original augmentations carries the
literal canonical mark into the relative smooth locus of the actual expansion. -/
theorem actualCommonNodalCanonicalMark_mem_smoothLocus
    [LocallyOfFinitePresentation (q f σ)]
    (hU : U.val ≤ f ⁻¹ᵁ (W σ U))
    (mark : Y ⟶ actualIdealDualRelativeProj σ.ker)
    (e : IdealDualCoefficientCokernel (I σ U) ≃ₗ[A U ⧸ I σ U] A U ⧸ I σ U)
    (hMark : (W σ U).ι ≫ mark =
      actualClosedMarkToAffineProj σ U e ≫ colimit.ι (actualAffineIdealDualProjDiagram σ.ker) U)
    {B T : Type} [CommRing B] [IsNoetherianRing B] [CommRing T] [Algebra B T] (u w : B)
    (ρ : R σ U →+* B) (hρ : ρ.Etale)
    (α : A U →+* T) (hα : α.Etale)
    (β : OriginalRing u w →ₐ[B] T) (hβ : β.toRingHom.Etale)
    (δ : T →ₐ[B] B)
    (hGround : α.comp (f.appLE (W σ U) U.val hU).hom = (algebraMap B T).comp ρ)
    (hRead : δ.toRingHom.comp α = ρ.comp (σ.app U.val).hom)
    (hJ : (I σ U).map α = (MarkedNodeIdeal u w).map β.toRingHom)
    (hDelta : δ.comp β = originalMark u w)
    (hKer : RingHom.ker δ.toRingHom = (MarkedNodeIdeal u w).map β.toRingHom)
    (x : Spec (CommRingCat.of B)) :
    mark ((Spec.map (CommRingCat.ofHom ρ) ≫ (WW σ U).fromSpec) x) ∈ (q f σ).smoothLocus := by
  obtain ⟨D⟩ := actualCommonNodalCanonicalMark_comparison f σ U hU mark e hMark
    u w ρ hρ α hα β hβ δ hGround hRead hJ hDelta hKer
  let v := Spec.map (CommRingCat.ofHom ρ) ≫ (WW σ U).fromSpec
  let : Etale v := D.baseEtale
  let : Etale D.left := D.leftEtale
  let : Etale D.right := D.rightEtale
  have hLeft : D.left ≫ q f σ = D.ground ≫ D.coefficient ≫ v := by
    change D.left ≫ actualIdealDualRelativeProj_toBase σ.ker ≫ f = _
    rw [← Category.assoc, D.left_cartesian.w, Category.assoc, D.old_over]
  have hRight : D.right ≫
      (intrinsicSymmetricProj_toBase (OriginalRing u w)
        (Module.Dual (OriginalRing u w) (MarkedNodeIdeal u w)) ≫ relativeAffineNodeProjection (u * w)) ≫ v =
      D.ground ≫ D.coefficient ≫ v := by
    rw [← Category.assoc D.right, ← Category.assoc D.right, D.right_cartesian.w]
    simpa only [Category.assoc] using congrArg (fun h => D.ground ≫ h ≫ v) D.node_over
  have hx : D.right (D.liftMark x) = markedNodeIntrinsicProjCanonicalMark u w x :=
    congrArg (fun g => g x) D.right_mark
  have hSmooth := actual_mem_smoothLocus_of_canonicalNodalMarkLift u w (q f σ) v D.left D.right
    (hLeft.trans hRight.symm) x (D.liftMark x) hx
  change (D.liftMark ≫ D.left) x ∈ (q f σ).smoothLocus at hSmooth
  rwa [D.left_mark] at hSmooth

end WP.AlgebraicGeometry.MarkedCurves
