import Papers.WP.Proof.External.Classical.ActualAmbientSectionBertini

/-! Choose one ambient coordinate at every positive-dimensional step.
Above dimension one the cut can be chosen integral. -/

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


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable (t : T ⟶ W) [IsClosedImmersion t] [IsIntegral T]
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q]

theorem ambient_coordinate (hg : HasGeneratedCharts q F) :
    ∃ s : F ⟶ unit W, pullInverseSection t s ≠ 0 ∧
      (1 < topologicalKrullDim T →
        IsIntegral (inverseSectionIdeal (pullInverseSection t s)
          (hg.cover.pullback t).frames).subscheme) := by
  by_cases hd : 1 < topologicalKrullDim T
  · let _ : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (t ≫ q)
    let _ : CompactSpace ↥T := QuasiCompact.compactSpace_of_compactSpace (t ≫ q)
    let _ : AlgebraicGeometry.IsNoetherian T := ⟨⟩
    obtain ⟨x, hx⟩ := Hyperplane.exists_high_dimension_point hd
    obtain ⟨U, hU, hu, s, e, he, h⟩ := hg (t x)
    let _ : Nonempty (t ⁻¹ᵁ U) := ⟨⟨x, hU⟩⟩
    obtain ⟨p, hp⟩ := ambient_independent t q e hu h (hx _ (t ⁻¹ᵁ U).isOpen hU)
    have hf := (hg.cover.pullback t).frames
    obtain ⟨S, hs, hc⟩ := finite_tests_for_prime_chart hf ⟨_, hu.preimage t⟩ x hU
    obtain ⟨y, hy, hr⟩ := ambient_prime_avoid t q e hu s he hg.cover.generated p hp (hs.insert x)
    exact ⟨y, (hy x (Set.mem_insert _ _)).ne_zero, fun _ =>
      hc _ (fun z hz => hy z (Set.mem_insert_of_mem _ hz)) hr⟩
  · obtain ⟨s, hs⟩ := hg.cover.generated (t (genericPoint T))
    exact ⟨s, (pulled_nonzero t hs).ne_zero, fun h => (hd h).elim⟩

theorem ambient_cut (hg : HasGeneratedCharts q F) {n : ℕ}
    (ht : topologicalKrullDim T ≤ ↑(n + 1)) :
    ∃ (R : Scheme.{0}) (i : R ⟶ T) (_ : IsClosedImmersion i) (s : F ⟶ unit W)
      (e : (Scheme.Modules.pullback t).obj F ≅ ideal i),
      e.hom ≫ inclusion i = pullInverseSection t s ∧ topologicalKrullDim R ≤ ↑n ∧
        (1 < topologicalKrullDim T → IsIntegral R) := by
  let _ : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (t ≫ q)
  let _ : CompactSpace ↥T := QuasiCompact.compactSpace_of_compactSpace (t ≫ q)
  let _ : AlgebraicGeometry.IsNoetherian T := ⟨⟩
  obtain ⟨s, hs, hi⟩ := ambient_coordinate t hg
  have hf := (hg.cover.pullback t).frames
  let a := (inverseSectionIdeal (pullInverseSection t s) hf).subschemeι
  let e := inverseSectionIdealIso (pullInverseSection t s) hf hs
  exact ⟨_, a, inferInstance, s, e, ideal_inclusion_eq _ hf hs,
    cartier_dimension_drop a (hf.ideal_equations e) ht, hi⟩

end GradedSections
end WP.NefFoundations
