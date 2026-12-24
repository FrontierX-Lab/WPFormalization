import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveFiniteProjectiveLineMap
import Mathlib.RingTheory.Polynomial.Ideal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinGluePair

/-! Two affine opens with smooth overlap over the complex residue field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

private abbrev V := (linePolynomialChart ℂ true).opensRange
private abbrev o := affinePoint ℂ 0 (IsLocalRing.closedPoint ℂ)

private theorem outside (y : projectiveLine ℂ) : y ∉ V ↔ y = o := by
  constructor
  · intro hy
    obtain ⟨i, x, hx⟩ := (lineTwoChartCover ℂ).exists_eq y
    change Bool at i
    cases i
    · change linePolynomialChart ℂ false x = y at hx
      subst y
      have h : x ∉ lineChartEmbedding ℂ ⁻¹ᵁ infinityOpen ℂ := by
        rw [← linePolynomialChart_infinity_range]
        exact hy
      rw [lineChart_preimage_infinityOpen] at h
      let e := Polynomial.evalRingHom (0 : ℂ)
      have hr : Set.range (PrimeSpectrum.comap e) =
          PrimeSpectrum.zeroLocus ({Polynomial.X} : Set (Polynomial ℂ)) := by
        unfold e
        rw [range_comap_of_surjective ℂ (Polynomial.evalRingHom (0 : ℂ))
          (fun b => ⟨Polynomial.C b, Polynomial.eval_C⟩), Polynomial.ker_evalRingHom,
          PrimeSpectrum.zeroLocus_span, map_zero, sub_zero]
      have hx' : x ∈ Set.range (PrimeSpectrum.comap e) := by
        rw [hr]
        exact Set.singleton_subset_iff.mpr (not_not.mp h)
      obtain ⟨z, hz⟩ := hx'
      rw [← hz, Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
      rfl
    exact (hy ⟨x, hx⟩).elim
  rintro rfl
  unfold V
  rw [linePolynomialChart_infinity_range]
  change IsLocalRing.closedPoint ℂ ∉ affinePoint ℂ 0 ⁻¹ᵁ infinityOpen ℂ
  rw [affinePoint_preimage_infinityOpen, PrimeSpectrum.basicOpen_zero]
  exact id

theorem field_opens {X : Scheme.{0}} {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFinitePresentation q]
    (F : PrestableFieldFibre q g) :
    ∃ U W : X.Opens, IsAffineOpen U ∧ IsAffineOpen W ∧ U ⊔ W = ⊤ ∧ Smooth (W.ι ≫ q) := by
  let : IsReduced X := atWorstNodal_isReduced q F.nodal
  obtain ⟨E, _, hE, hV, _⟩ := exists_actualNodalCurve_finiteProjectiveLineMap_smoothPoles q F
  let T := q.smoothLocus
  let N : (projectiveLine ℂ).Opens :=
    ⟨(E '' (T : Set X)ᶜ)ᶜ, (E.isClosedMap _ T.isOpen.isClosed_compl).isOpen_compl⟩
  have ho : o ∈ N := by
    rintro ⟨x, hx, he⟩
    have h : x ∈ (E ⁻¹ᵁ V) ⊔ T := hV.symm ▸ Opens.mem_top x
    exact h.elim ((outside _).mpr he) hx
  obtain ⟨L, hL, hl, hn⟩ := exists_isAffineOpen_mem_and_subset (U := N) ho
  let W := E ⁻¹ᵁ L
  have hW : W ≤ T := by
    intro x hx
    by_contra h
    exact hn hx ⟨x, h, rfl⟩
  refine ⟨E ⁻¹ᵁ V, W, (isAffineOpen_opensRange _).preimage E, hL.preimage E, ?_, ?_⟩
  · apply top_unique
    intro x _
    by_cases hm : E x ∈ V
    · exact Or.inl hm
    exact Or.inr (show E x ∈ L by rwa [(outside _).mp hm])
  let : Smooth (T.ι ≫ q) := smoothLocus_openRestriction_smooth q
  rw [← X.homOfLE_ι hW, Category.assoc]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue
