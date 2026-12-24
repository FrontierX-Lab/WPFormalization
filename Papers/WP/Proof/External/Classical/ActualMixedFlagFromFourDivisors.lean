import Papers.WP.Proof.External.Classical.ActualCutFromTwoDivisors
import Papers.WP.Proof.External.Classical.ActualGeneratedInverseChart

/-! Three mixed point cuts from four ordinary divisors of the original inverse systems. -/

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

variable [IsProper q]

/-- On a given integral surface flag, take two integral curve members and
one further member of each system moving off the corresponding curve.
The curves, members, and the chart use only the original inverse modules.
Their schematic intersections provide all three terminal cuts and their
correct common scale, including for systems on the two axes. -/
theorem MixedCartierFlagSlice.of_four_divisors
    {D E : W.Modules} {m n : ℕ} {T U V R S : Scheme.{0}} {t : T ⟶ W}
    (flag : TwoLineFlag D E m n t) [IsIntegral T] [IsIntegral U] [IsIntegral V]
    (hd : HasUnitFrames D) (he : HasUnitFrames E)
    (a : U ⟶ T) (b : V ⟶ T) (a' : R ⟶ T) (b' : S ⟶ T)
    [IsClosedImmersion a] [IsClosedImmersion b]
    [IsClosedImmersion a'] [IsClosedImmersion b']
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)
    (ha : (Scheme.Modules.pullback t).obj D ≅ ideal a)
    (hb : (Scheme.Modules.pullback t).obj E ≅ ideal b)
    (ha' : (Scheme.Modules.pullback t).obj D ≅ ideal a')
    (hb' : (Scheme.Modules.pullback t).obj E ≅ ideal b')
    (hxx : ¬ Set.range a ⊆ Set.range a') (hxy : ¬ Set.range a ⊆ Set.range b)
    (hyy : ¬ Set.range b ⊆ Set.range b')
    (H : T.Opens) (h : GeneratedInverseChart (t ≫ q) ((Scheme.Modules.pullback t).obj E) H)
    (hz : Set.range b ∩ Set.range b' ⊆ (H : Set T)) :
    MixedCartierFlagSlice q D E m n := by
  let _ := flag.flag.isClosedImmersion
  have hf := hd.pullback t
  have hg := he.pullback t
  obtain ⟨O, F, hO, ho, ⟨d₁⟩⟩ := hf.inverse_coordinates
  obtain ⟨P, G, hP, hp, ⟨d₂⟩⟩ := hg.inverse_coordinates
  exact .of_generated_chart flag _ _ O P F G a b hO hP ho hp da db d₁ d₂
    (d₁.symm ≪≫ ha) (d₂.symm ≪≫ hb)
    (curveIntersectionCut _ da hxx) (curveIntersectionCut _ da hxy)
    (curveIntersectionCut _ db hyy)
    (curveIntersectionCut_cartier da hxx hf d₁ ha')
    (curveIntersectionCut_cartier da hxy hg d₂ hb)
    (curveIntersectionCut_cartier db hyy hg d₂ hb')
    H (h.to_pencil d₂) ((curveIntersectionCut_support db hyy).trans hz)

end WP.NefFoundations
