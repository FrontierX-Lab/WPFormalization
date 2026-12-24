import Papers.WP.Proof.External.Classical.ActualIntegratedForgetfulLaws

/-! Simultaneous pure and mixed identification from complementary tests on
the original classes. No cohomological pushforward is supplied. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

open WP.AlgebraicGeometry WP.Geometry.MarkedFubiniStudy WP.Analysis.DifferentialPolynomials
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
open WP.Geometry.ProjectiveRealCohomology WP.Geometry.ProjectiveCohomologyComputation
open WP.Geometry.ProjectiveStokes WP.Geometry.ProjectiveDeRham WP.Geometry.ProjectiveWedge
open WP.V5.GenuineChildCut WP.V5.GenuineChildCut.OneBoundary MeasureTheory
open scoped ENNReal

attribute [local instance] complexStableOnePointCohomologyCommRing

variable (D : ∀ g n, DMClasses.{0} g n)

theorem realization_of_integral_tests (h : LowAreaFibers D)
    (hr : ∀ g n, Stable g n → 2 ≤ dimension g n → ∀ i j : Fin n, i ≠ j →
      MarkedChartRelabelling (D g n) (Equiv.swap i j))
    (hf : ∀ g n, Stable g n → 0 < dimension g n → IntegralTestsAt (D g n) (D g (n + 1)))
    (hdvv : GeometricPartitionDVV D) (P : PsiTheory) :
    ∃ I : IntersectionRealization.{0} P, I.classes = D := by
  obtain ⟨ht, ⟨b, hb, hc, h4⟩, A, _, pull, S, push, hS, hp, a, ha, hk, h1⟩ := h
  have he : ∀ i, (D 0 4).kappa₁ = (D 0 4).psi i := by
    rw [h4]
    exact actualFourMarkedIntrinsicLogarithmicClass_eq_psi
  have hd : (D 0 4).integral (D 0 4).kappa₁ = 1 := by
    rw [h4]
    exact actualFourMarkedIntrinsicLogarithmicClass_pairing
  have hs : (D 0 4).kappa₁ ^ 2 = 0 := by
    rw [h4]
    exact fourMarked_logarithmic_square
  have hψ : (D 1 1).integral ((D 1 1).psi 0) = 1 / 24 := by
    rw [h1]
    exact complexStableOnePointCotangentPairing
  have hrel := cotangentRelabelling_of_higher D
    (fun g n hg hd' => cotangent_relabelling_of_swaps _ (hr g n hg hd')) ht he
  have H : ∀ g n, Stable g n → IntegralTestsAt (D g n) (D g (n + 1)) := by
    intro g n hg
    by_cases hpos : 0 < dimension g n
    · exact hf g n hg hpos
    unfold Stable at hg
    unfold dimension at hpos
    obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    rw [ht]
    exact .of_push (trinion_forgetfulAt (D 0 4) he hd hs)
  have S := forgetfulSections_of_integralTests D H
  rw [PsiTheory.eq_of_unique P topologicalPsiTheory]
  exact ⟨tauRealizationOfPartitions D (geometricPsi_of_actualTrinion D ht)
    ((geometricPsi_torus D).trans hψ) (geometricPsi_symmetry D hrel)
    (geometricPsi_string D S) (geometricPsi_dilaton D S) hdvv
    (kappaProjection_of_integralTests D H), rfl⟩

end WP.External.TopPairing
