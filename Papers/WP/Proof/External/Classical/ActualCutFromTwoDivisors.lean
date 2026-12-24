import Papers.WP.Proof.External.Classical.ActualCurveIntersectionCut

/-! Cartier point sequences and flag extensions directly from closed divisors. -/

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

variable {T Y Z : Scheme.{0}} {v : Z ⟶ W} [IsClosedImmersion v] {D E : W.Modules}

/-- An ideal isomorphic to any invertible module has local Cartier equations. -/
theorem HasUnitFrames.ideal_equations (hd : HasUnitFrames D) (e : D ≅ ideal v) :
    CartierEquations v := by
  obtain ⟨O, hO, ho, ⟨F⟩⟩ := hd.affine_cover
  exact cartierEquations_of_framedIdeal v D O hO ho F e

/-- Two closed divisors on the surface suffice for the entire point sequence. -/
theorem curveIntersectionCut_cartier [IsProper q] [IsIntegral Y] {a : Y ⟶ W}
    [IsClosedImmersion a] (da : topologicalKrullDim Y ≤ 1)
    (h : ¬ Set.range a ⊆ Set.range v) (hd : HasUnitFrames D)
    {L : W.Modules} (d : D ≅ lineDual L) (e : D ≅ ideal v) :
    CartierPoint a L (curveIntersectionCut q da h) := by
  have hv := hd.ideal_equations e
  exact ⟨Z, v, pullback.fst a v, pullback.snd a v, inferInstance, inferInstance,
    IsPullback.of_hasPullback a v, rfl, hv, cartier_pullback_of_noncontainment a v hv h,
    ⟨d.symm ≪≫ e⟩⟩

variable {m n : ℕ} {t : T ⟶ W} {i : Y ⟶ T} [IsClosedImmersion i]

/-- Extend a flag by an actual member of the first system. -/
theorem TwoLineFlag.left_of_ideal (f : TwoLineFlag D E m n t) (hd : HasUnitFrames D)
    (e : (Scheme.Modules.pullback t).obj D ≅ ideal i) : TwoLineFlag D E (m + 1) n (i ≫ t) :=
  .left t i f inferInstance ((hd.pullback t).ideal_equations e) ⟨e⟩

/-- Extend a flag by an actual member of the second system. -/
theorem TwoLineFlag.right_of_ideal (f : TwoLineFlag D E m n t) (he : HasUnitFrames E)
    (e : (Scheme.Modules.pullback t).obj E ≅ ideal i) : TwoLineFlag D E m (n + 1) (i ≫ t) :=
  .right t i f inferInstance ((he.pullback t).ideal_equations e) ⟨e⟩

end WP.NefFoundations
