import Papers.WP.Proof.External.Classical.ActualMovingDualDivisor

/-! The mixed Cartier flag requires only two integral curves. -/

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

variable [IsProper q] [Infinite K]

/-- From two integral curve members and generation on the surface,
move each of the three final intersections independently. In particular
the two initial members may be equal, and neither self-intersection needs
a chosen moving representative, a chosen point scheme, or transversality. -/
theorem MixedCartierFlagSlice.of_two_curves
    {D E : W.Modules} {m n : ℕ} {T U V : Scheme.{0}} {t : T ⟶ W}
    (flag : TwoLineFlag D E m n t) [IsIntegral T] [IsIntegral U] [IsIntegral V]
    (hd : HasUnitFrames D) (he : HasUnitFrames E)
    (a : U ⟶ T) (b : V ⟶ T) [IsClosedImmersion a] [IsClosedImmersion b]
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)
    (ha : (Scheme.Modules.pullback t).obj D ≅ ideal a)
    (hb : (Scheme.Modules.pullback t).obj E ≅ ideal b)
    (gd : DualGenerated ((Scheme.Modules.pullback t).obj D))
    (ge : ∀ x : T, ∃ H : T.Opens, x ∈ H ∧
      GeneratedInverseChart (t ≫ q) ((Scheme.Modules.pullback t).obj E) H) :
    MixedCartierFlagSlice q D E m n := by
  let _ := flag.flag.isClosedImmersion
  have hf := hd.pullback t
  have hg := he.pullback t
  have g := dualGenerated_of_charts ge
  let x := genericPoint ↥U
  let y := genericPoint ↥V
  obtain ⟨H, hy, h⟩ := ge (b y)
  obtain ⟨R, r, hr, ⟨er⟩, h₁⟩ := exists_divisor_off_point (q := t ≫ q) hf gd (a x)
  obtain ⟨S, s, hs, ⟨es⟩, h₂⟩ := exists_divisor_off_point (q := t ≫ q) hg g (a x)
  obtain ⟨B, v, hv, ⟨ev⟩, hyy, hz⟩ :=
    exists_moving_divisor_in_chart (q := t ≫ q) hg g b db H y hy
  have hxx : ¬ Set.range a ⊆ Set.range r := fun z => h₁ (z ⟨x, rfl⟩)
  have hxy : ¬ Set.range a ⊆ Set.range s := fun z => h₂ (z ⟨x, rfl⟩)
  obtain ⟨O, F, hO, ho, ⟨d₁⟩⟩ := hf.inverse_coordinates
  obtain ⟨P, G, hP, hp, ⟨d₂⟩⟩ := hg.inverse_coordinates
  exact .of_generated_chart flag _ _ O P F G a b hO hP ho hp da db d₁ d₂
    (d₁.symm ≪≫ ha) (d₂.symm ≪≫ hb)
    (curveIntersectionCut _ da hxx) (curveIntersectionCut _ da hxy)
    (curveIntersectionCut _ db hyy)
    (curveIntersectionCut_cartier da hxx hf d₁ er)
    (curveIntersectionCut_cartier da hxy hg d₂ es)
    (curveIntersectionCut_cartier db hyy hg d₂ ev)
    H (h.to_pencil d₂) ((curveIntersectionCut_support db hyy).trans hz)

end WP.NefFoundations
