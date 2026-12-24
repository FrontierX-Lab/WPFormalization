import Papers.WP.Proof.External.Classical.ActualHighDimensionNeighborhood

/-! Extract two independent section ratios on an affine chart of dimension
at least two. The chart may then be shrunk. -/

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

/-- An actual section trivializes the inverse line, and two other sections
give independent coordinates in this trivialization. -/
def IndependentInverseChart (q : W ⟶ Spec (CommRingCat.of K)) (L : W.Modules) (U : W.Opens) :
    Prop :=
  ∃ (s : L ⟶ unit W) (e : L.over U ≅ (unit W).over U), s.over U = e.hom ∧
    ∃ p : Bool → (L ⟶ unit W),
      letI := (affineGroundConstants q U).hom.toAlgebra
      AlgebraicIndependent K (fun i => inverseChartRatio e (p i))

theorem GeneratedInverseChart.independent [IsIntegral W] (h : GeneratedInverseChart q L U)
    (hd : 1 < topologicalKrullDim U) : IndependentInverseChart q L U := by
  obtain ⟨hu, s, e, hs, hg⟩ := h
  let _ := (affineGroundConstants q U).hom.toAlgebra
  have he : 1 < ringKrullDim Γ(W, U) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change 1 < topologicalKrullDim (Spec Γ(W, U))
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hu.isoSpec.hom.homeomorph.isHomeomorph]
    exact hd
  let _ : Nonempty U := by
    by_contra! hn
    have hz := topologicalKrullDim_zero_of_discreteTopology U
    exact (not_le.mpr hd) (hz.trans zero_le_one)
  obtain ⟨p, hp, hi⟩ := Hyperplane.independent_generators hg he
  choose a ha using hp
  refine ⟨s, e, hs, a, ?_⟩
  rwa [show (fun i => inverseChartRatio e (a i)) = p from funext ha]

/-- A generating cover provides a suitable chart as soon as the whole
scheme has dimension greater than one. -/
theorem HasGeneratedCharts.independent [IsIntegral W] (h : HasGeneratedCharts q L)
    (hd : 1 < topologicalKrullDim W) :
    ∃ U : W.affineOpens, Nonempty U.val ∧ IndependentInverseChart q L U.val := by
  obtain ⟨x, hx⟩ := Hyperplane.exists_high_dimension_point hd
  obtain ⟨V, hv, hg⟩ := h x
  exact ⟨⟨V, hg.1⟩, ⟨⟨x, hv⟩⟩, hg.independent (hx V V.isOpen hv)⟩

end WP.NefFoundations
