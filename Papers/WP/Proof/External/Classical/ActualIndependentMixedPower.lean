import Papers.WP.Proof.External.Classical.ActualIndependentChartRestriction

/-! Multiplying by a locally invertible global section preserves independent
ratios, even after restriction to a closed subscheme. -/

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

variable (t : T ⟶ W) {H : T.Opens}

private def restrictLocalIso (e : L.over U ≅ M.over U) (h : V ≤ U) :
    L.over V ≅ M.over V where
  hom := restrict W L M h e.hom
  inv := restrict W M L h e.inv
  hom_inv_id := by rw [← restrict_compose, Iso.hom_inv_id, restrict_identity]
  inv_hom_id := by rw [← restrict_compose, Iso.inv_hom_id, restrict_identity]

theorem IndependentInverseChart.pull_precompose
    (h : IndependentInverseChart (t ≫ q) ((Scheme.Modules.pullback t).obj M) H)
    (s : L ⟶ M) (e : L.over U ≅ M.over U) (hs : s.over U = e.hom) (hh : H ≤ t ⁻¹ᵁ U) :
    IndependentInverseChart (t ≫ q) ((Scheme.Modules.pullback t).obj L) H := by
  refine h.precompose ((Scheme.Modules.pullback t).map s)
    (restrictLocalIso (localPullOverIso t U e) hh) ?_
  rw [← restrict_over T _ hh, ← localPullSection_over, hs]
  rfl

theorem IndependentInverseChart.tensor_pull
    (h : IndependentInverseChart (t ≫ q) ((Scheme.Modules.pullback t).obj M) H)
    (g : HasSectionFrame L U) (hh : H ≤ t ⁻¹ᵁ U) :
    IndependentInverseChart (t ≫ q)
      ((Scheme.Modules.pullback t).obj ((lineStep L).obj M)) H := by
  obtain ⟨s, e, hs⟩ := g
  exact h.pull_precompose t (sectionContraction s M) _ (sectionContraction_frame s e M hs) hh

theorem IndependentInverseChart.iterate_pull
    (h : IndependentInverseChart (t ≫ q) ((Scheme.Modules.pullback t).obj M) H)
    (g : HasSectionFrame L U) (hh : H ≤ t ⁻¹ᵁ U) (n : ℕ) :
    IndependentInverseChart (t ≫ q)
      ((Scheme.Modules.pullback t).obj ((powerStep L n).obj M)) H := by
  induction n generalizing M with
  | zero => exact h
  | succ n ih => exact ih (h.tensor_pull t g hh)

end WP.NefFoundations
