import Papers.WP.Proof.External.Classical.ActualDisjointPairingZero

/-! Nonzero mixed pairings on integral slices cannot occur below dimension two. -/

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

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {J : CartierPairing A q} {x y : A}
    {T R S : Scheme.{0}} {t : T ⟶ W}

variable [IsClosedImmersion t] [IsProper q] [Infinite K] [IsIntegral T]

/-- A first section avoids a point of the curve. The second avoids the
whole finite support of the first. This argument works also in dimension zero. -/
theorem CartierPairing.on_curve_zero (hx : J.represents L x) (hy : J.represents M y)
    (ho : J.represents (SheafOfModules.unit W.ringCatSheaf) 0)
    (hl : HasSectionCover L) (hm : HasSectionCover M)
    (d : topologicalKrullDim T ≤ 1) (z : A) :
    J.integral t (x * y * z) = 0 := by
  let p := genericPoint ↥T
  have hf := hl.pullback t
  have hg := hm.pullback t
  obtain ⟨R, a, ha, ⟨da⟩, hp⟩ :=
    exists_divisor_off_point (q := t ≫ q) hf.frames hf.generated p
  let V : T.Opens := ⟨(Set.range a)ᶜ, a.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨S, b, hb, ⟨db⟩, _, hv⟩ :=
    exists_moving_divisor_in_chart (q := t ≫ q) hg.frames hg.generated (𝟙 T) d V p hp
  have hdis : Disjoint (Set.range a) (Set.range b) := by
    apply Set.disjoint_left.mpr
    intro u hu hu'
    exact (hv ⟨⟨u, rfl⟩, hu'⟩) hu
  exact CartierPairing.disjoint_zero hx hy ho a b
    (hf.frames.ideal_equations da) (hg.frames.ideal_equations db) da db hdis z

/-- It suffices to find integral members on schemes of dimension greater than one. -/
theorem CartierPairing.above_curve_of_nonzero (hx : J.represents L x) (hy : J.represents M y)
    (ho : J.represents (SheafOfModules.unit W.ringCatSheaf) 0)
    (hl : HasSectionCover L) (hm : HasSectionCover M) {z : A}
    (hn : J.integral t (x * y * z) ≠ 0) : 1 < topologicalKrullDim T :=
  lt_of_not_ge fun h => hn (CartierPairing.on_curve_zero hx hy ho hl hm h z)

end WP.NefFoundations
