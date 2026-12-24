import Papers.WP.Proof.External.Classical.ActualInverseSectionAvoidance

/-! The complement of a chart meeting an integral proper curve is finite on that curve. -/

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


open Scheme.IdealSheafData

variable {V : Scheme.{0}} [IsIntegral V] (b : V ⟶ W) [IsClosedImmersion b]

include q in
/-- The missing points are the support of the schematic intersection
with the closed complement of the chart. -/
theorem curve_complement_finite [IsProper q]
    (d : topologicalKrullDim V ≤ 1) (H : W.Opens) (x : V) (hx : b x ∈ H) :
    (Set.range b \ (H : Set W)).Finite := by
  let Z : Closeds W := ⟨(H : Set W)ᶜ, H.isOpen.isClosed_compl⟩
  let v := (vanishingIdeal Z).subschemeι
  have hv : Set.range v = (H : Set W)ᶜ :=
    (range_subschemeι _).trans (coe_support_vanishingIdeal Z)
  have hn : ¬ Set.range b ⊆ Set.range v := by
    rw [hv]
    exact fun h => h ⟨x, rfl⟩ hx
  let f := pullback.fst b v
  let p := f ≫ b ≫ q
  let _ : IsLocallyNoetherian (pullback b v) := LocallyOfFiniteType.isLocallyNoetherian p
  let _ : CompactSpace ↥(pullback b v : Scheme.{0}) := QuasiCompact.compactSpace_of_compactSpace p
  let _ : IsLocallyArtinian (pullback b v) :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero (curve_pullback_zero_dimensional d hn)
  let _ : Finite ↥(pullback b v : Scheme.{0}) := finite_of_compact_of_discrete
  have hr : Set.range f = b ⁻¹' Set.range v := by
    rw [← f.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker,
      show f.ker = v.ker.comap b from ker_fst_of_isClosedImmersion v b, support_comap,
      Closeds.coe_preimage, Scheme.Hom.support_ker, v.isClosedEmbedding.isClosed_range.closure_eq]
  apply (Set.finite_range (f ≫ b)).subset
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  obtain ⟨z, hz⟩ : y ∈ Set.range f := by
    rw [hr, hv]
    exact hy
  exact ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩

end WP.NefFoundations
