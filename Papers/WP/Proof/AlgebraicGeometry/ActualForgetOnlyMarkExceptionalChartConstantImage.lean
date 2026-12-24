import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkExceptionalChartData
import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedKernel

/-! The original exceptional chart sends its entire contracted component to the
same point of the original geometric section Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem toSpecΓ_apply_eq_of_groundConstants {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (h : Function.Bijective (constants q)) (x z : X) :
    X.toSpecΓ x = X.toSpecΓ z := by
  let E := (RingEquiv.ofBijective (constants q).hom h).toCommRingCatIso
  let e := Scheme.Spec.mapIso E.op
  have he : e.hom = Spec.map (constants q) := rfl
  apply e.hom.homeomorph.injective
  change (X.toSpecΓ ≫ e.hom) x = (X.toSpecΓ ≫ e.hom) z
  rw [he]
  change (X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop)) x =
    (X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop)) z
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]
  exact Subsingleton.elim _ _

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev X := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev t := pullback.fst F.prestable.projection y

variable [IsReduced (X F y)] [IsNoetherian (X F y)] [IsProper (q F y)]
    {m n : ℕ} (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))
    (e : Fin (n + 1) ≃ IrreducibleComponent (X F y)) (j : Fin (n + 1))
    (D : ActualForgetOnlyMarkExceptionalChartData F y O A e j)

private abbrev normalized := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν := (actualGenericStalkCoproductMap (X F y)).fromNormalization
private abbrev π := actualNormalizationComponentι (q F y) e j ≫ ν F y
private abbrev V (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev W := actualZariskiLineSectionProj_generatedOpen (V F y O) (u F y O A)
private abbrev G := actualZariskiLineSectionRing_grade (V F y O) (u F y O A)
private abbrev P := Proj.basicOpen (G F y O A)
  (actualZariskiLineSectionRing_gradeInclusion (V F y O) (u F y O A) D.degree D.sectionPower)
private abbrev U := actualZariskiLinePowerSections_nonvanishing (V F y O) (u F y O A) D.sectionPower
private abbrev unit (i k : Fin m) : IsUnit (u F y O A i k) :=
  (actualOpenFrameTransition O A i k).isUnit.map ((t F y).app (O i ⊓ O k)).hom
private abbrev c := actualZariskiLineSectionProj_generatedMap (V F y O) (u F y O A) (unit F y O A)

include D in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5300000 in
-- Lift to the actual affine standard open before using the constants of the original component.
/-- Two original points from the exceptional component have the same canonical image. -/
theorem actualForgetOnlyMarkExceptionalChart_sameImage
    (x z : (W F y O A).toScheme) (hx : x.val ∈ Set.range (π F y e j))
    (hz : z.val ∈ Set.range (π F y e j)) : c F y O A x = c F y O A z := by
  let Z := actualReducedCurveComponent (e j)
  let v := actualIntegralSchemeNormalizationMap Z
  let i := actualReducedCurveComponentι (e j)
  let r : normalized F y e j ⟶ Spec (CommRingCat.of K) := π F y e j ≫ q F y
  let _ : IsFinite v := actualIntegralSchemeNormalizationMap_finite (i ≫ q F y)
  let _ : IsProper r := by
    change IsProper ((actualNormalizationComponentι (q F y) e j ≫ ν F y) ≫ q F y)
    rw [actualNormalizationComponentι_comp_normalization]
    exact inferInstanceAs (IsProper ((v ≫ i) ≫ q F y))
  let hConst := actualProperConnectedReduced_groundConstants_bijective r
  have hπ : Set.range (π F y e j) ⊆ Set.range (W F y O A).ι := by
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ (π F y e j) ⁻¹ᵁ U F y O A e j D := D.exceptional_full.symm ▸ Opens.mem_top s
    have hle : U F y O A e j D ≤ W F y O A :=
      iSup_le fun k => le_iSup (fun a :
        (Σ d : ℕ, {h : actualZariskiLinePowerSections (V F y O) (u F y O A) d // 0 < d}) ×
          Fin m => actualZariskiLinePowerSections_chartOpen (V F y O) (u F y O A) a.1.2.val a.2)
        (⟨⟨D.degree, ⟨D.sectionPower, D.positive⟩⟩, k⟩)
    exact ⟨⟨π F y e j s, hle hs⟩, rfl⟩
  let b := IsOpenImmersion.lift (W F y O A).ι (π F y e j) hπ
  have hb : b ≫ (W F y O A).ι = π F y e j := IsOpenImmersion.lift_fac _ _ _
  have hP : Set.range (b ≫ c F y O A) ⊆ Set.range (P F y O A e j D).ι := by
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ (b ≫ c F y O A) ⁻¹ᵁ P F y O A e j D := by
      have hPre : (b ≫ c F y O A) ⁻¹ᵁ P F y O A e j D = ⊤ := by
        rw [Scheme.Hom.comp_preimage, P,
          actualZariskiLineSectionProj_generatedMap_preimage (V F y O) (u F y O A)
            D.sectionPower D.positive (unit F y O A),
          ← Scheme.Hom.comp_preimage, hb]
        exact D.exceptional_full
      rw [hPre]
      exact Opens.mem_top s
    exact ⟨⟨(b ≫ c F y O A) s, hs⟩, rfl⟩
  let f := IsOpenImmersion.lift (P F y O A e j D).ι (b ≫ c F y O A) hP
  have hf : f ≫ (P F y O A e j D).ι = b ≫ c F y O A := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨s, hxs⟩ := hx
  obtain ⟨v, hzv⟩ := hz
  have hs : b s = x := Subtype.ext ((congrArg (fun a => a s) hb).trans hxs)
  have hv : b v = z := Subtype.ext ((congrArg (fun a => a v) hb).trans hzv)
  have hAffine : IsAffineOpen (P F y O A e j D) :=
    Proj.isAffineOpen_basicOpen (G F y O A) _
      ⟨D.sectionPower, rfl⟩ D.positive
  let _ : IsAffine (P F y O A e j D).toScheme := hAffine
  have hEqual : f s = f v := by
    let σ := (P F y O A e j D).toScheme.toSpecΓ
    apply (asIso σ).hom.homeomorph.injective
    change (f ≫ (P F y O A e j D).toScheme.toSpecΓ) s =
      (f ≫ (P F y O A e j D).toScheme.toSpecΓ) v
    rw [Scheme.toSpecΓ_naturality]
    exact congrArg (Spec.map f.appTop) (toSpecΓ_apply_eq_of_groundConstants r hConst s v)
  rw [← hs, ← hv]
  change (b ≫ c F y O A) s = (b ≫ c F y O A) v
  rw [← hf]
  exact congrArg (P F y O A e j D).ι hEqual

end WP.AlgebraicGeometry.MarkedCurves
