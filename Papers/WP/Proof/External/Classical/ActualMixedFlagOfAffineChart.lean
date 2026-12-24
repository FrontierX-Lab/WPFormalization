import Papers.WP.Proof.External.Classical.ActualGeneratedAffinePencilChart

/-! Mixed Cartier flags using ordinary degree-one coordinates on one affine chart. -/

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

/-- Geometric constructor for the flag input. No global cohomology group
or evaluation-map surjectivity occurs among its hypotheses. -/
theorem MixedCartierFlagSlice.of_generated_chart
    {D E : W.Modules} {m n : ℕ} {T U V : Scheme.{0}} {t : T ⟶ W}
    (flag : TwoLineFlag D E m n t) [IsIntegral T] [IsIntegral U] [IsIntegral V]
    (L M : T.Modules) {ι κ : Type} (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P j)))
    (a : U ⟶ T) (b : V ⟶ T) [IsClosedImmersion a] [IsClosedImmersion b]
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (ho : ∀ i, IsAffineOpen (O i)) (hp : ∀ j, IsAffineOpen (P j))
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)
    (d₁ : (Scheme.Modules.pullback t).obj D ≅ lineDual (columnPower L O F 1))
    (d₂ : (Scheme.Modules.pullback t).obj E ≅ lineDual (columnPower M P G 1))
    (ha : lineDual (columnPower L O F 1) ≅ ideal a)
    (hb : lineDual (columnPower M P G 1) ≅ ideal b)
    (X Y Z : SurfacePointCut (t ≫ q))
    (xx : CartierPoint a (columnPower L O F 1) X) (xy : CartierPoint a (columnPower M P G 1) Y)
    (yy : CartierPoint b (columnPower M P G 1) Z)
    (H : T.Opens) (h : GeneratedPencilChart (t ≫ q) (columnPower M P G 1) H)
    (hz : Set.range Z.i ⊆ (H : Set T)) :
    MixedCartierFlagSlice q D E m n := by
  have test := h.interpolates P hP (actualFramedLinePower_overFrame M P G 1) Z hz
  exact ⟨T, t, X, Y, Z, flag, inferInstance, L, M, ι, κ, O, P, F, G, U, V, a, b,
    hO, hP, ho, hp, inferInstance, inferInstance, inferInstance, inferInstance,
    da, db, ⟨d₁⟩, ⟨d₂⟩, ⟨ha⟩, ⟨hb⟩, xx, xy, yy, test⟩

end WP.NefFoundations
