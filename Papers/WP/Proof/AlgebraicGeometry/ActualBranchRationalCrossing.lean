import Papers.WP.Proof.AlgebraicGeometry.ActualBranchMeetingComponents

/-! Every singular point of a genus-zero prestable curve is shared by distinct components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q]

theorem genus_zero_smooth_off_overlap (F : PrestableFieldFibre q 0) {x : X}
    (hx : x ∉ irreducibleComponentOverlap X) : x ∈ q.smoothLocus := by
  have := (actual_prestable_fibre_finite_componentOverlaps F).1
  obtain ⟨Z, hxZ⟩ := exists_actualSingleComponentOpen_of_not_mem_overlap hx
  obtain ⟨j, hj, he, hr⟩ := actualGenusZero_closedComponent_exists_line q F Z.val Z.property
  let U := actualSingleComponentOpen Z
  have : Surjective (j ∣_ U) := by
    constructor
    intro t
    obtain ⟨y, hy⟩ : t.val ∈ Set.range j := by
      rw [hr]
      exact actualSingleComponentOpen_subset Z t.property
    have hyU : j y ∈ U := by rw [hy]; exact t.property
    exact ⟨⟨y, hyU⟩, Subtype.ext ((morphismRestrict_base_coe j U _).trans hy)⟩
  have : IsIso (j ∣_ U) := isIso_of_isClosedImmersion_of_surjective (j ∣_ U)
  have hs : Smooth (U.ι ≫ q) := by
    have h : (j ∣_ U) ≫ U.ι ≫ q = (j ⁻¹ᵁ U).ι ≫ lineStructureMorphism K := by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, he]
    have hh := congrArg (fun f => inv (j ∣_ U) ≫ f) h
    rw [IsIso.inv_hom_id_assoc] at hh
    rw [hh]
    have : Smooth (lineStructureMorphism K) := originalProjectiveLine_smooth K
    infer_instance
  change (⟨x, hxZ⟩ : U) ∈ U.ι ⁻¹ᵁ q.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top_iff.mpr hs]
  exact Set.mem_univ _

theorem genus_zero_crossing (F : PrestableFieldFibre q 0) {x : X}
    (hx : x ∉ q.smoothLocus) : Crossing x := by
  apply Crossing.of_overlap
  by_contra h
  exact hx (genus_zero_smooth_off_overlap q F h)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
