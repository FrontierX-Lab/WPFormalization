import Papers.WP.Proof.External.Classical.ActualIdealOfSectionImage

/-! Detecting the complement of the zero scheme in residue fields at arbitrary points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {L : W.Modules}

/-- At least one section of the inverse line has nonzero pairing in the residue field. -/
def DualSectionNonzeroAt (s : L ⟶ unit W) (x : W) : Prop :=
  ∃ (U : W.affineOpens) (hx : x ∈ U.val) (z : Γ(L, U.val)),
    W.evaluation U.val x hx (Scheme.Modules.Hom.app s U.val z) ≠ 0

/-- The linear system has no base point on the original scheme. -/
def DualGenerated (L : W.Modules) : Prop :=
  ∀ x : W, ∃ s : L ⟶ unit W, DualSectionNonzeroAt s x

theorem DualSectionNonzeroAt.ne_zero {s : L ⟶ unit W} {x : W}
    (h : DualSectionNonzeroAt s x) : s ≠ 0 := by
  obtain ⟨U, hx, z, hz⟩ := h
  rintro rfl
  exact hz (map_zero (W.evaluation U.val x hx).hom)

/-- Testing even a nonclosed point excludes it from the full closed subscheme. -/
theorem DualSectionNonzeroAt.off (hl : HasUnitFrames L) {s : L ⟶ unit W} {x : W}
    (h : DualSectionNonzeroAt s x) : x ∉ Set.range (inverseSectionIdeal s hl).subschemeι := by
  obtain ⟨U, hx, z, hz⟩ := h
  rw [Scheme.IdealSheafData.range_subschemeι]
  intro hh
  have hm := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hx).mp hh
  apply (W.mem_zeroLocus_iff _ x).mp hm (Scheme.Modules.Hom.app s U.val z) ⟨z, rfl⟩
  exact (W.evaluation_ne_zero_iff_mem_basicOpen x hx _).mp hz

/-- The denominator of a chart is nonzero everywhere on that chart. -/
theorem GeneratedInverseChart.nonzero {U : W.Opens} (h : GeneratedInverseChart q L U) :
    ∃ s : L ⟶ unit W, ∀ x ∈ U, DualSectionNonzeroAt s x := by
  obtain ⟨hu, s, d, hs, _⟩ := h
  refine ⟨s, fun x hx => ?_⟩
  let E := actualOpenFrameSections d le_rfl
  refine ⟨⟨U, hu⟩, hx, E.symm 1, ?_⟩
  have e : Scheme.Modules.Hom.app s U (E.symm 1) = (1 : Γ(W, U)) := by
    change (s.over U).val.app (op (Over.mk (𝟙 U))) (E.symm 1) = _
    rw [hs]
    exact E.apply_symm_apply _
  change W.evaluation U x hx (Scheme.Modules.Hom.app s U (E.symm 1)) ≠ 0
  rw [e, map_one]
  exact one_ne_zero

/-- A cover by ordinary generated charts gives a base point free system. -/
theorem dualGenerated_of_charts
    (h : ∀ x : W, ∃ U : W.Opens, x ∈ U ∧ GeneratedInverseChart q L U) : DualGenerated L := by
  intro x
  obtain ⟨U, hx, hu⟩ := h x
  obtain ⟨s, hs⟩ := hu.nonzero
  exact ⟨s, hs x hx⟩

end WP.NefFoundations
