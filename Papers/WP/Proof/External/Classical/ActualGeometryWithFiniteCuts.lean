import Papers.WP.Proof.External.Classical.ActualCofinalFiniteCuts
import Papers.WP.Proof.External.Classical.ActualGeometryWithSectionCuts

/-! Cofinal Cartier tests by finite interpolation at nonzero middle terms on the same measured
geometry, allowing zero degrees and either sign of the common scale. -/

noncomputable section
set_option autoImplicit false
namespace WP.External.TopPairing
open Set MeasureTheory WP.NefFoundations

theorem nef_on_geometry_of_finite_cuts {P : PsiTheory}
    (G : WeilPeterssonGeometry.{0, 0} P) (g : ℕ)
    (cuts : CofinalFiniteCuts ℂ (G.classes g 1).integral
      ((G.classes g 1).psi 0) (G.classes g 1).kappa₁ (dimension g 1)) :
    ∃ N : OnePointNefRealization.{0} P g, N.realization = G.toIntersectionRealization := by
  let B := G.classes g 1
  let C : NefIntersectionCalculus B :=
    { Nef := twoClassCone (B.psi 0) B.kappa₁
      teissier := cuts.teissier }
  refine ⟨⟨G.toIntersectionRealization, C, ?_, ?_⟩, rfl⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, by simp [B]⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, by simp [B]⟩

variable (D : ∀ g n, DMClasses.{0} g n)

theorem exists_common_geometry_of_finite_cuts (h : LowAreaFibers D)
    (hr : ∀ g n, Stable g n → 2 ≤ dimension g n → ∀ i j : Fin n, i ≠ j →
      MarkedChartRelabelling (D g n) (Equiv.swap i j))
    (hf : ∀ g n, Stable g n → 0 < dimension g n → IntegralTestsAt (D g n) (D g (n + 1)))
    (hdvv : GeometricPartitionDVV D)
    {M : ∀ _g n : ℕ, (Fin n → ℝ) → Type} [∀ g n L, MeasurableSpace (M g n L)]
    (μ : ∀ g n L, Measure (M g n L))
    (ht : ∀ L : Fin 3 → ℝ, (∀ i, 0 ≤ L i) → μ 0 3 L univ = 1)
    (h4 : ∀ L : Fin 4 → ℝ, (∀ i, 0 ≤ L i) → FourMarkedSeams (μ 0 4 L) L)
    (h1 : ∀ L : Fin 1 → ℝ, (∀ i, 0 ≤ L i) → OneHoledSeams (μ 1 1 L) (L 0))
    (ha : ∀ g n, Stable g n → 2 ≤ dimension g n → OrientedLocalGeometry (D g n) (μ g n))
    (cuts : ∀ g, 2 ≤ g → CofinalFiniteCuts ℂ (D g 1).integral
      ((D g 1).psi 0) (D g 1).kappa₁ (dimension g 1)) (P : PsiTheory) :
    ∃ G : WeilPeterssonGeometry.{0, 0} P, G.classes = D ∧ G.Moduli = M ∧
      (∀ g n L, HEq (G.wpMeasure g n L) (μ g n L)) ∧
      (∀ g n L, wpVolume G g n L = (μ g n L univ).toReal) ∧
      ∀ g : ℕ, 2 ≤ g → ∃ N : OnePointNefRealization.{0} P g,
        N.realization = G.toIntersectionRealization := by
  obtain ⟨I, hI⟩ := realization_of_integral_tests D h hr hf hdvv P
  obtain ⟨G, hG, hM, hμ, hv⟩ := exists_wp_of_realized_integrals D h I hI μ ht h4 h1 ha
  have hc : G.classes = D := congrArg IntersectionRealization.classes hG |>.trans hI
  refine ⟨G, hc, hM, hμ, hv, ?_⟩
  intro g hg
  apply nef_on_geometry_of_finite_cuts
  rw [hc]
  exact cuts g hg

end WP.External.TopPairing
