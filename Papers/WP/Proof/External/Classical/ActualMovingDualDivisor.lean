import Papers.WP.Proof.External.Classical.ActualFiniteCurveComplement

/-! Construction of a moving divisor with intersection contained in a prescribed chart. -/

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

variable [hq : IsProper q] [IsIntegral W]

include hq in
/-- A single global section nonzero at one point yields a divisor missing that point. -/
theorem exists_divisor_off_point (hl : HasUnitFrames L) (hg : DualGenerated L) (x : W) :
    ∃ (Z : Scheme.{0}) (v : Z ⟶ W), IsClosedImmersion v ∧
      Nonempty (L ≅ ideal v) ∧ x ∉ Set.range v := by
  let _ : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace ↥W := QuasiCompact.compactSpace_of_compactSpace q
  let _ : AlgebraicGeometry.IsNoetherian W := ⟨⟩
  obtain ⟨s, hs⟩ := hg x
  exact ⟨_, (inverseSectionIdeal s hl).subschemeι, inferInstance,
    ⟨inverseSectionIdealIso s hl hs.ne_zero⟩, hs.off hl⟩

include hq in
/-- Move the section to be nonzero at one point of the given curve
and at all the points outside the chosen open. -/
theorem exists_moving_divisor_in_chart [Infinite K]
    (hl : HasUnitFrames L) (hg : DualGenerated L) {V : Scheme.{0}} [IsIntegral V]
    (b : V ⟶ W) [IsClosedImmersion b] (d : topologicalKrullDim V ≤ 1)
    (H : W.Opens) (x : V) (hx : b x ∈ H) :
    ∃ (Z : Scheme.{0}) (v : Z ⟶ W), IsClosedImmersion v ∧ Nonempty (L ≅ ideal v) ∧
      (¬ Set.range b ⊆ Set.range v) ∧ Set.range b ∩ Set.range v ⊆ (H : Set W) := by
  let _ : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace ↥W := QuasiCompact.compactSpace_of_compactSpace q
  let _ : AlgebraicGeometry.IsNoetherian W := ⟨⟩
  have hc := curve_complement_finite (q := q) b d H x hx
  obtain ⟨s, hs⟩ := hg.avoid (q := q) (hc.insert (b x))
  have hn := hs (b x) (Set.mem_insert _ _)
  refine ⟨_, (inverseSectionIdeal s hl).subschemeι, inferInstance,
    ⟨inverseSectionIdealIso s hl hn.ne_zero⟩, fun h => hn.off hl (h ⟨x, rfl⟩), ?_⟩
  rintro y ⟨hy, hv⟩
  by_contra h
  exact (hs y (Set.mem_insert_of_mem _ ⟨hy, h⟩)).off hl hv

end WP.NefFoundations
