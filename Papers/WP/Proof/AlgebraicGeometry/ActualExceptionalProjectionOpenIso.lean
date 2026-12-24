import Papers.WP.Proof.AlgebraicGeometry.ActualExceptionalProjectionFibreAndOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualRetainedComponentsFromOpen

/-! On the complement of the marked image, the actual comparison is an isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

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

private abbrev ν := (actualGenericStalkCoproductMap (X F y)).fromNormalization
private abbrev π := actualNormalizationComponentι (q F y) e j ≫ ν F y
private abbrev V (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev W := actualZariskiLineSectionProj_generatedOpen (V F y O) (u F y O A)
private abbrev G := actualZariskiLineSectionRing_grade (V F y O) (u F y O A)
private abbrev unit (i k : Fin m) : IsUnit (u F y O A i k) :=
  (actualOpenFrameTransition O A i k).isUnit.map ((t F y).app (O i ⊓ O k)).hom
private abbrev c := actualZariskiLineSectionProj_generatedMap (V F y O) (u F y O A) (unit F y O A)


private abbrev marked := (cartesianStableFamily F y).prestable.marks 0 (IsLocalRing.closedPoint K)

set_option maxHeartbeats 2100000 in
-- Compare the actual maps out of the normalization and the reduced component.
omit [IsAlgClosed K] in
private theorem normalizedExceptionalImage : Set.range (π F y e j) = (e j).val := by
  let i := actualReducedCurveComponentι (e j)
  let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  let _ : Surjective v := actualIntegralSchemeNormalizationMap_surjective (i ≫ q F y)
  have hi : Set.range i = (e j).val := by
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  rw [π, actualNormalizationComponentι_comp_normalization]
  change Set.range (i ∘ v) = _
  rw [Set.range_comp, v.surjective.range_eq, Set.image_univ, hi]

include D in
set_option maxRecDepth 5200 in
set_option maxHeartbeats 5200000 in
-- Compare the inverse images pointwise on the same generated open before gluing the local charts.
/-- The closed image of the exceptional component has a single point. The original
map out of the geometric fibre is an isomorphism over its open complement. -/
theorem actualExceptionalProjection_complement_isIso
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hMark : marked F y ∈ (e j).val)
    (hW : W F y O A = ⊤) (b : X F y ⟶ Proj (G F y O A))
    (hb : (W F y O A).ι ≫ b = c F y O A) [Surjective b] [IsProper b] :
    ∃ hClosed : IsClosed ({b (marked F y)} : Set (Proj (G F y O A))),
      IsIso (b ∣_ (⟨{b (marked F y)}ᶜ, hClosed.isOpen_compl⟩ : (Proj (G F y O A)).Opens)) := by
  obtain ⟨hFibre, hOpen⟩ := actualExceptionalProjection_fibre_and_open F y O A e j D
    hO hAff hRange hMark hW b hb
  have himage : b '' (e j).val = {b (marked F y)} := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hFibre x).mpr hx
    · intro ha
      change a = b (marked F y) at ha
      rw [ha]
      exact ⟨marked F y, hMark, rfl⟩
  have hClosed : IsClosed ({b (marked F y)} : Set (Proj (G F y O A))) := by
    rw [← himage]
    exact b.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ (e j).property)
  let V : (Proj (G F y O A)).Opens := ⟨{b (marked F y)}ᶜ, hClosed.isOpen_compl⟩
  refine ⟨hClosed, actualRestrict_isIso_of_injectiveOn_and_localOpen b V ?_ hOpen⟩
  let L (x : X F y) : (W F y O A).toScheme := ⟨x, by rw [hW]; trivial⟩
  have hL (x : X F y) : c F y O A (L x) = b x := by
    rw [← hb]
    rfl
  intro x hx w _ h
  have hn : (L x).val ∉ Set.range (π F y e j) := by
    rw [normalizedExceptionalImage F y e j]
    exact fun hmem => hx ((hFibre x).mpr hmem)
  have heq := actualForgetOnlyMarkGeometricCanonicalComparison_singletonFibre_offBadComponent
    F y O A e j hO hAff hRange hMark (unit F y O A) (L x) (L w) hn
      (by rw [hL, hL, h])
  exact congrArg Subtype.val heq

end WP.AlgebraicGeometry.MarkedCurves
