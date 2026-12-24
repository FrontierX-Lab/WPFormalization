import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicBaseChange
import Papers.WP.Proof.Geometry.ActualIntrinsicCommonFrameMatching

/-! The exact original whole marking ideal has the same inverse-image
map for successive and composite changes of stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {B C D : Scheme.{0}} {g n : ℕ}
  (F : StableMarkedCurveFamily B g n) (f : C ⟶ B) (t : D ⟶ C)

private abbrev middleFamily := cartesianStableFamily F f
private abbrev iteratedFamily := cartesianStableFamily (middleFamily F f) t
private abbrev directFamily := cartesianStableFamily F (t ≫ f)

private abbrev markingInclusion {S : Scheme.{0}} (H : StableMarkedCurveFamily S g n) :=
  (actualStableMarkingDivisorIdeal H).subschemeι

private abbrev markedAssociator :
    MarkedFamilyIso (iteratedFamily F f t).prestable.projection
      (directFamily F f t).prestable.projection
      (iteratedFamily F f t).prestable.marks (directFamily F f t).prestable.marks :=
  iteratedCartesianMarkedIso F.prestable.projection f t F.prestable.marks F.prestable.section_eq

private abbrev firstProjection := pullback.fst F.prestable.projection f
private abbrev secondProjection := pullback.fst (middleFamily F f).prestable.projection t
private abbrev directProjection := pullback.fst F.prestable.projection (t ≫ f)

private theorem projection_comp :
    (markedAssociator F f t).iso.hom ≫ directProjection F f t =
      secondProjection F f t ≫ firstProjection F f :=
  iteratedPullbackIso_fst F.prestable.projection f t

private def markedDivisorAssociatorMap :=
  (actualStableMarkingDivisor_familyIso (H := iteratedFamily F f t)
    (F := directFamily F f t) (markedAssociator F f t)).hom ≫
    pullback.snd (markedAssociator F f t).iso.hom (markingInclusion (directFamily F f t))

private theorem markedDivisorAssociator_comm :
    markingInclusion (iteratedFamily F f t) ≫ (markedAssociator F f t).iso.hom =
      markedDivisorAssociatorMap F f t ≫ markingInclusion (directFamily F f t) := by
  let a := markedAssociator F f t
  let i₀ := markingInclusion (directFamily F f t)
  let i₂ := markingInclusion (iteratedFamily F f t)
  let E := actualStableMarkingDivisor_familyIso (H := iteratedFamily F f t)
    (F := directFamily F f t) a
  have h : E.hom ≫ pullback.fst a.iso.hom i₀ = i₂ :=
    actualStableMarkingDivisor_familyIso_fst a
  change i₂ ≫ a.iso.hom = (E.hom ≫ pullback.snd a.iso.hom i₀) ≫ i₀
  rw [← h, Category.assoc, Category.assoc, pullback.condition]

set_option maxHeartbeats 650000 in
-- Both diagrams are the actual kernel comparisons of the whole marking inclusions.
/-- The whole original marking ideal commutes with composing any two
scheme base changes of the stable marked family. -/
theorem actualStableMarkingIdealModule_baseChangeMap_comp :
    let α := (markedAssociator F f t).iso.hom
    let p₁ := firstProjection F f
    let p₂ := secondProjection F f t
    let p₀ := directProjection F f t
    ((Scheme.Modules.pullbackComp α p₀ ≪≫
      Scheme.Modules.pullbackCongr (projection_comp F f t) ≪≫
      (Scheme.Modules.pullbackComp p₂ p₁).symm).app
      (actualStableMarkingIdealModule F)).hom ≫
      (Scheme.Modules.pullback p₂).map (actualStableMarkingIdealModule_baseChangeMap F f) ≫
      actualStableMarkingIdealModule_baseChangeMap (middleFamily F f) t =
    (Scheme.Modules.pullback α).map (actualStableMarkingIdealModule_baseChangeMap F (t ≫ f)) ≫
      (actualStableMarkingIdealModule_familyIso (H := iteratedFamily F f t)
        (F := directFamily F f t) (markedAssociator F f t)).hom := by
  intro α p₁ p₂ p₀
  let i := markingInclusion F
  let i₁ := markingInclusion (middleFamily F f)
  let i₂ := markingInclusion (iteratedFamily F f t)
  let i₀ := markingInclusion (directFamily F f t)
  let q₁ := actualStableMarkingDivisor_baseChangeMap F f
  let q₂ := actualStableMarkingDivisor_baseChangeMap (middleFamily F f) t
  let q₀ := actualStableMarkingDivisor_baseChangeMap F (t ≫ f)
  let qα := markedDivisorAssociatorMap F f t
  have h₁ : i₁ ≫ p₁ = q₁ ≫ i := (actualStableMarkingDivisor_baseChange_isPullback F f).w
  have h₂ : i₂ ≫ p₂ = q₂ ≫ i₁ :=
    (actualStableMarkingDivisor_baseChange_isPullback (middleFamily F f) t).w
  have h₀ : i₀ ≫ p₀ = q₀ ≫ i := (actualStableMarkingDivisor_baseChange_isPullback F (t ≫ f)).w
  have ha : i₂ ≫ α = qα ≫ i₀ := markedDivisorAssociator_comm F f t
  have he : α ≫ p₀ = p₂ ≫ p₁ := projection_comp F f t
  have hq : qα ≫ q₀ = q₂ ≫ q₁ := by
    apply (cancel_mono i).mp
    rw [Category.assoc, Category.assoc, ← h₀, ← h₁, ← Category.assoc qα,
      ← Category.assoc q₂, ← ha, ← h₂, Category.assoc, Category.assoc, he]
  let h := compositeSquare i i₁ i₂ p₁ q₁ h₁ p₂ q₂ h₂
  let M := ideal i
  let a := (Scheme.Modules.pullbackComp α p₀).app M
  let b := (Scheme.Modules.pullbackCongr he).app M
  let c := (Scheme.Modules.pullbackComp p₂ p₁).app M
  let u := (Scheme.Modules.pullback p₂).map (beta i i₁ p₁ q₁ h₁) ≫ beta i₁ i₂ p₂ q₂ h₂
  let v := (Scheme.Modules.pullback α).map (beta i i₀ p₀ q₀ h₀) ≫ beta i₀ i₂ α qα ha
  have hu : c.inv ≫ u = beta i i₂ (p₂ ≫ p₁) (q₂ ≫ q₁) h :=
    beta_comp i i₁ i₂ p₁ q₁ h₁ p₂ q₂ h₂
  have hv : a.inv ≫ v = b.hom ≫ beta i i₂ (p₂ ≫ p₁) (q₂ ≫ q₁) h :=
    kernelPath_comp i i₀ i₂ p₀ q₀ h₀ α qα ha _ _ he hq h
  change (a ≪≫ b ≪≫ c.symm).hom ≫ u = v
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hu, ← hv, Iso.hom_inv_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
