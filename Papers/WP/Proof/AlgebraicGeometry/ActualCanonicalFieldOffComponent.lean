import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkRelativeSmoothImage
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalComparisonOutside

/-! Points away from the marked component on the actual canonical image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves


variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K] [CharZero K]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev O (i : Fin D.size) := (D.opens i).val
private abbrev u (i j : Fin D.size) := (actualOpenFrameTransition (O F D) D.frame i j).val
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F)
  (fun i j => (actualOpenFrameTransition (O F D) D.frame i j).isUnit)
private abbrev c := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h
private abbrev y := Spec.algebraMap K K
private abbrev G := cartesianStableFamily F (y (K := K))
private abbrev X := (G F).prestable.curve
private abbrev q := (G F).prestable.projection
private abbrev t := pullback.fst (p F) (y (K := K))
private abbrev σ := (G F).prestable.marks
private abbrev xMark := σ F 0 (IsLocalRing.closedPoint K)

private abbrev V (i : Fin D.size) := t F ⁻¹ᵁ O F D i
private abbrev w := actualZariskiGluedLine_restrictTransition (O F D) (u F D) (t F)
private abbrev W := actualZariskiLineSectionProj_generatedOpen (V F D) (w F D)
private abbrev B := gradedProjToCoefficients (actualAffineSectionRing_grade (p F) (O F D) (u F D))
private abbrev unit (i j : Fin D.size) : IsUnit (w F D i j) :=
  (actualOpenFrameTransition (O F D) D.frame i j).isUnit.map
    ((t F).app (O F D i ⊓ O F D j)).hom
private abbrev raw := actualZariskiLineSectionProj_generatedMap (V F D) (w F D) (unit F D)

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (X F)) (j : Fin (n + 1))

set_option maxRecDepth 6200 in
set_option maxHeartbeats 6500000 in
-- Compare the affine image with the graded Proj over the same field via both projections.
/-- A geometric point outside the marked irreducible component is alone
in its fibre under the actual map to the canonical image. -/
theorem actualCanonicalField_off_marked_component (hm : xMark F ∈ (e j).val)
    (x z : X F) (hx : x ∉ (e j).val)
    (he : c F D h (t F x) = c F D h (t F z)) : x = z := by
  let _ : IsReduced (X F) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (X F) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F) := (F.prestable.geometricFibres K y).proper
  have hr : Set.range (actualNormalizationComponentι (q F) e j ≫
      (actualGenericStalkCoproductMap (X F)).fromNormalization) = (e j).val := by
    rw [actualNormalizationComponentι_comp_normalization]
    let i := actualReducedCurveComponentι (e j)
    let d := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
    let _ : Surjective d := actualIntegralSchemeNormalizationMap_surjective (i ≫ q F)
    change Set.range (i ∘ d) = _
    rw [Set.range_comp, d.surjective.range_eq, Set.image_univ]
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  obtain ⟨hW, E, _, hc⟩ := actualForgetOnlyMarkCanonicalSectionProj_geometricMap
    F (O F D) D.frame K D.covers (fun i => (D.opens i).property) h
  have hw : W F D = ⊤ := hW
  let _ : IsIso (y (K := K)) := by
    rw [y, Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    infer_instance
  let b := E.hom ≫ pullback.fst (B F D) y
  let _ : IsIso b := by unfold b; infer_instance
  let lift : X F → (W F D).toScheme := fun v => ⟨v, by rw [hw]; exact Opens.mem_top v⟩
  have hcomp : raw F D ≫ b = (W F D).ι ≫ t F ≫ c F D h ≫ (a F D).imageι := by
    have eq : c F D h ≫ (a F D).imageι =
        actualForgetOnlyMarkCanonical_globalComparison F (O F D) D.frame
          D.covers (fun i => (D.opens i).property) h :=
      (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
        (O F D) D.frame D.covers (fun i => (D.opens i).property) h).2.2.1
    rw [eq]
    exact hc
  have hb (v : X F) : b (raw F D (lift v)) = (a F D).imageι (c F D h (t F v)) :=
    congrArg (fun f : (W F D).toScheme ⟶ _ => f (lift v)) hcomp
  have hraw : raw F D (lift x) = raw F D (lift z) :=
    b.homeomorph.injective ((hb x).trans ((congrArg (a F D).imageι he).trans (hb z).symm))
  have hoff : x ∉ Set.range (actualNormalizationComponentι (q F) e j ≫
      (actualGenericStalkCoproductMap (X F)).fromNormalization) := by rwa [hr]
  have hl := actualForgetOnlyMarkGeometricCanonicalComparison_singletonFibre_offBadComponent
    F y (O F D) D.frame e j D.covers (fun i => (D.opens i).property) h hm (unit F D)
    (lift x) (lift z) hoff hraw
  exact congrArg (fun i : (W F D).toScheme => i.val) hl

end WP.AlgebraicGeometry.MarkedCurves
