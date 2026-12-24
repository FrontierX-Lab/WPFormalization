import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange
import Papers.WP.Proof.Geometry.Node.NonzeroProjectiveLineIso
import Papers.WP.Proof.Geometry.Node.OriginalMarkedIdealSheaf
import Mathlib.RingTheory.Polynomial.Ideal

/-! The ideal of the original reduced zero and infinity points on either polynomial chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.OriginalMarkedCartier
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private abbrev P := projectiveLine K
private abbrev A := Spec (CommRingCat.of (Polynomial K))
private abbrev c (b : Bool) := linePolynomialChart K b
private abbrev ε := CommRingCat.ofHom
  (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom
private abbrev z := Spec.map (ε K)
private abbrev p (b : Bool) := z K ≫ c K b

private theorem false_range : (c K false).opensRange = lineZChart K := by
  change ((lineZChartIso K).inv ≫ (lineZChart K).ι).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

private theorem preimage_same (b : Bool) :
    (c K b) ⁻¹' Set.range (p K b) = Set.range (z K) := by
  ext x
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, (c K b).injective hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩

private theorem preimage_other (b : Bool) :
    (c K b) ⁻¹' Set.range (p K (!b)) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨u, hu⟩
  have h : c K b x ∈ (c K b).opensRange := ⟨x, rfl⟩
  rw [← hu] at h
  cases b
  · rw [false_range] at h
    change u ∈ infinityPoint K ⁻¹ᵁ lineZChart K at h
    rw [infinityPoint_preimage_z] at h
    exact h
  · rw [linePolynomialChart_infinity_range] at h
    change u ∈ affinePoint K 0 ⁻¹ᵁ infinityOpen K at h
    rw [affinePoint_preimage_infinityOpen, PrimeSpectrum.basicOpen_zero] at h
    exact h

private theorem range_on_chart {D : Scheme.{0}} (d : D ⟶ P K)
    (hD : Set.range d = Set.range (affinePoint K 0) ∪ Set.range (infinityPoint K)) (b : Bool) :
    Set.range (pullback.fst (c K b) d) = Set.range (z K) := by
  rw [Scheme.Pullback.range_fst, hD, Set.preimage_union]
  change (c K b) ⁻¹' Set.range (p K false) ∪ (c K b) ⁻¹' Set.range (p K true) = _
  cases b
  · have hOther : (c K false) ⁻¹' Set.range (p K true) = ∅ := preimage_other K false
    rw [preimage_same K false, hOther, Set.union_empty]
  · have hOther : (c K true) ⁻¹' Set.range (p K false) = ∅ := preimage_other K true
    rw [preimage_same K true, hOther, Set.empty_union]

set_option maxRecDepth 2600 in
set_option maxHeartbeats 1800000 in
-- Pass through the actual reduced pullback in each of the two original affine charts.
/-- The original two-endpoint reduced ideal has generator `X` on each original polynomial
chart, read as a genuine section of that affine chart's structure sheaf. -/
theorem actualProjectiveLineTwoEndpointIdeal_top {D : Scheme.{0}} [IsReduced D]
    (d : D ⟶ P K) [IsClosedImmersion d]
    (hD : Set.range d = Set.range (affinePoint K 0) ∪ Set.range (infinityPoint K)) (b : Bool) :
    (d.ker.comap (c K b)).ideal ⟨⊤, isAffineOpen_top (A K)⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv Polynomial.X} := by
  let B := pullback (c K b) d
  let i : B ⟶ A K := pullback.fst (c K b) d
  let : IsReduced B := isReduced_of_isOpenImmersion (pullback.snd (c K b) d)
  let : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (pullback.fst (c K b) d))
  let : IsClosedImmersion (z K) := IsClosedImmersion.spec_of_surjective (ε K)
    (Polynomial.eval_surjective (0 : K))
  obtain ⟨e, he⟩ := reducedClosedImmersion_exists_iso_of_range_eq i (z K) (range_on_chart K d hD b)
  have hKer : i.ker = (z K).ker := calc
    i.ker = (e.hom ≫ z K).ker := congrArg Scheme.Hom.ker he.symm
    _ = _ := Scheme.Hom.ker_comp_of_isIso _ _
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion d (c K b)]
  change i.ker.ideal _ = _
  rw [hKer]
  change (Spec.map (ε K)).ker.ideal _ = _
  rw [specMap_kernel_top]
  have hEval : RingHom.ker (ε K).hom = Ideal.span {(Polynomial.X : Polynomial K)} := by
    change RingHom.ker (Polynomial.evalRingHom (0 : K)) = _
    rw [Polynomial.ker_evalRingHom, map_zero, sub_zero]
  rw [hEval]
  exact span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).commRingCatIsoToRingEquiv _

end WP.AlgebraicGeometry.MarkedCurves
