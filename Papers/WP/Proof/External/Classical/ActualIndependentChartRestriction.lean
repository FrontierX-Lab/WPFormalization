import Papers.WP.Proof.External.Classical.ActualBertiniSectionAvoidance

/-! Two independent section ratios survive arbitrary nonempty shrinking
and precomposition by a map invertible on the chart. -/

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

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

theorem inverseChartRatio_shrink (e : L.over U ≅ (unit W).over U) (s : L ⟶ unit W)
    (h : V ≤ U) : inverseChartRatio (restrictedFrame W L e h) s =
      W.presheaf.map (homOfLE h).op (inverseChartRatio e s) := by
  unfold inverseChartRatio
  rw [← restrict_over W s h]
  exact unitSectionEquiv_restrict W (unit W) h (e.inv ≫ s.over U)

theorem IndependentInverseChart.shrink [IsIntegral W] [Nonempty V]
    (a : IndependentInverseChart q L U) (h : V ≤ U) : IndependentInverseChart q L V := by
  obtain ⟨s, e, hs, p, hp⟩ := a
  refine ⟨s, restrictedFrame W L e h, ?_, p, ?_⟩
  · rw [← restrict_over W s h, hs]
    rfl
  let _ := (affineGroundConstants q U).hom.toAlgebra
  let _ := (affineGroundConstants q V).hom.toAlgebra
  let f : Γ(W, U) →ₐ[K] Γ(W, V) :=
    { (W.presheaf.map (homOfLE h).op).hom with
      commutes' := fun r => ConcreteCategory.congr_hom (affineGroundConstants_restrict q h) r }
  have hf : Function.Injective f := map_injective_of_isIntegral W (homOfLE h)
  have he : (fun i => inverseChartRatio (restrictedFrame W L e h) (p i)) =
      f ∘ (fun i => inverseChartRatio e (p i)) :=
    funext fun i => inverseChartRatio_shrink e (p i) h
  rw [he]
  exact hp.map hf.injOn

theorem IndependentInverseChart.precompose (h : IndependentInverseChart q M U)
    (s : L ⟶ M) (e : L.over U ≅ M.over U) (hs : s.over U = e.hom) :
    IndependentInverseChart q L U := by
  obtain ⟨p, d, hp, y, hy⟩ := h
  refine ⟨s ≫ p, e ≪≫ d, ?_, fun i => s ≫ y i, ?_⟩
  · change s.over U ≫ p.over U = e.hom ≫ d.hom
    rw [hs, hp]
  have he : (fun i => inverseChartRatio (e ≪≫ d) (s ≫ y i)) =
      (fun i => inverseChartRatio d (y i)) := by
    funext i
    change unitSectionEquiv W (unit W) U ((d.inv ≫ e.inv) ≫ s.over U ≫ (y i).over U) = _
    rw [hs, Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  rwa [he]

end WP.NefFoundations
