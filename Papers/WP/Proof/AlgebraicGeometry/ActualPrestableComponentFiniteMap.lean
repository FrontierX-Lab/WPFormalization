import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveFiniteProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalReducedFieldCurves
import Papers.WP.Proof.AlgebraicGeometry.ActualProperRelativeFiniteClosedFibre

/-! A chart test for finiteness of a map on an entire prestable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData WP.Geometry.Prestable WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {g n : ℕ}

set_option maxHeartbeats 1250000 in
-- Each reduced component is a genuine integral scheme with its own dimension comparison.
/-- Meeting a chart and its complement on every component rules out all contracted
components. The target can be the actual base change of a relative line. -/
theorem actualPrestableProperMap_finite_of_chart_meets_components
    {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g)
    (e : X ⟶ Y) [IsProper e] (U : Y.Opens)
    (h : ∀ Z ∈ irreducibleComponents X, ∃ x ∈ Z, ∃ y ∈ Z, e x ∈ U ∧ e y ∉ U) :
    IsFinite e := by
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : IsReduced X := atWorstNodal_isReduced q F.nodal
  apply WPPapers.actualProper_isFinite_of_finiteOn_components e
  intro Z hZ
  let Z₀ : Closeds X := ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  let I := vanishingIdeal Z₀
  let i := I.subschemeι
  have hi : Set.range i = Z := I.range_subschemeι
  have hCi : Set.range i ∈ irreducibleComponents X := hi.symm ▸ hZ
  let : IsReduced I.subscheme := vanishingIdeal_subscheme_isReduced Z₀
  let : IsIntegral I.subscheme := actualReducedClosedComponent_isIntegral i hCi
  let : NoetherianSpace ↥I.subscheme := i.isClosedEmbedding.isInducing.noetherianSpace
  have hDim := actualNodal_closedComponent_dimension_eq_one q F.nodal i hCi
  obtain ⟨x, hx, y, hy, hxU, hyU⟩ := h Z hZ
  obtain ⟨x₀, rfl⟩ := (hi.symm ▸ hx : x ∈ Set.range i)
  obtain ⟨y₀, rfl⟩ := (hi.symm ▸ hy : y ∈ Set.range i)
  have hne : (i ≫ e) x₀ ≠ (i ≫ e) y₀ :=
    fun he => hyU (he ▸ (show (i ≫ e) x₀ ∈ U from hxU))
  exact actualIntegralCurve_properNonconstant_isFinite (i ≫ e) hDim.le hne

variable {R : Type} [CommRing R] [IsLocalRing R]
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)

set_option maxHeartbeats 1750000 in
-- Test the nonconstant restrictions on exactly the original closed-fibre pullback.
/-- A map to a separated relative target is finite if the stated finite chart and
its complement meet every component above one geometric closed point. -/
theorem actualPrestableRelativeMap_finite_of_closed_chart
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of R)) [IsSeparated p]
    (e : F.curve ⟶ Y) (he : e ≫ p = F.projection) (U : Y.Opens) (B : F.curve.Opens)
    (hU : e ⁻¹ᵁ U = B) (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (z : Spec (CommRingCat.of K)) (hz : b z = IsLocalRing.closedPoint R)
    (h : ∀ Z ∈ irreducibleComponents ↥(pullback F.projection b : Scheme.{0}),
      ∃ x ∈ Z, ∃ y ∈ Z,
      pullback.fst F.projection b x ∈ B ∧ pullback.fst F.projection b y ∉ B) :
    IsFinite e := by
  let : IsProper (e ≫ p) := he.symm ▸ F.proper
  let : IsProper e := IsProper.of_comp e p
  apply actualProperRelativeMap_isFinite_of_localClosedFibreBaseChange e p b z hz
  let E := actualBaseChangedRelativeMap e p b
  let H := isPullback_actualBaseChangedRelativeMap e p b
  let : IsProper E := MorphismProperty.of_isPullback (P := @IsProper) H.flip inferInstance
  have P : PrestableFieldFibre (pullback.snd (e ≫ p) b) g := by
    rw [he]
    exact F.geometricFibres K b
  have hm : ∀ Z ∈ irreducibleComponents ↥(pullback (e ≫ p) b : Scheme.{0}),
      ∃ x ∈ Z, ∃ y ∈ Z,
      pullback.fst (e ≫ p) b x ∈ B ∧ pullback.fst (e ≫ p) b y ∉ B := by
    rw [he]
    exact h
  have hChart (x : ↥(pullback (e ≫ p) b : Scheme.{0})) :
      E x ∈ (pullback.fst p b) ⁻¹ᵁ U ↔ pullback.fst (e ≫ p) b x ∈ B := by
    rw [← hU]
    change (E ≫ pullback.fst p b) x ∈ U ↔ (pullback.fst (e ≫ p) b ≫ e) x ∈ U
    rw [actualBaseChangedRelativeMap_fst]
  apply actualPrestableProperMap_finite_of_chart_meets_components
    (pullback.snd (e ≫ p) b) P E ((pullback.fst p b) ⁻¹ᵁ U)
  intro Z hZ
  obtain ⟨x, hx, y, hy, hxB, hyB⟩ := hm Z hZ
  exact ⟨x, hx, y, hy, (hChart x).mpr hxB, fun hy' => hyB ((hChart y).mp hy')⟩

end WP.AlgebraicGeometry.MarkedCurves
