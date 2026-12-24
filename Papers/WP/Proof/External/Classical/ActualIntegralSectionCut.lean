import Papers.WP.Proof.External.Classical.ActualCartierDimensionDrop

/-! The one remaining geometric choice for an individual cutting system. -/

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

/-- A single-section irreducibility condition. It asks about the actual
zero scheme of one section on each integral closed subscheme above curve
dimension. It contains no flag, degree, pairing, or dimension conclusion. -/
def IntegralSectionsAboveCurve (L : W.Modules) : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ W) [IsClosedImmersion t] [IsIntegral T],
    1 < topologicalKrullDim T →
      ∃ s : (Scheme.Modules.pullback t).obj L ⟶ unit T, s ≠ 0 ∧
        ∃ h : HasUnitFrames ((Scheme.Modules.pullback t).obj L),
          IsIntegral (inverseSectionIdeal s h).subscheme

variable [IsClosedImmersion t] [IsProper q] [IsIntegral T]

include q in
/-- The Cartier, module, and dimension assertions follow from a single
integral section. The choice does not need to mark any next divisor. -/
theorem IntegralSectionsAboveCurve.cut (h : IntegralSectionsAboveCurve L)
    (ht : 1 < topologicalKrullDim T) {n : ℕ}
    (hd : topologicalKrullDim T ≤ ((n + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ (R : Scheme.{0}) (a : R ⟶ T), IsIntegral R ∧ IsClosedImmersion a ∧
      CartierEquations a ∧ Nonempty ((Scheme.Modules.pullback t).obj L ≅ ideal a) ∧
      topologicalKrullDim R ≤ ↑n := by
  let _ : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (t ≫ q)
  let _ : CompactSpace ↥T := QuasiCompact.compactSpace_of_compactSpace (t ≫ q)
  let _ : AlgebraicGeometry.IsNoetherian T := ⟨⟩
  obtain ⟨s, hs, hl, hi⟩ := h t ht
  let a := (inverseSectionIdeal s hl).subschemeι
  let d := inverseSectionIdealIso s hl hs
  have he := hl.ideal_equations d
  exact ⟨_, a, hi, inferInstance, he, ⟨d⟩, cartier_dimension_drop a he hd⟩

end WP.NefFoundations
