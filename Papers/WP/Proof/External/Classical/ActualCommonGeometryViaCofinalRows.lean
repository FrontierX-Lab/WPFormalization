import Papers.WP.Proof.External.Classical.ActualCommonGeometryViaOneCurve
import Papers.WP.Proof.External.Classical.ActualCofinalCartierRows

/-! One cofinal family of twists, retaining the same geometric intersection
realization for all genera and for the measured volume polynomial. -/

noncomputable section
set_option autoImplicit false
namespace WP.NefFoundations
open WP.External

theorem actualOnePointNefOfCofinalRows {K : Type} [Field K] {P : PsiTheory}
    (I : IntersectionRealization.{0} P) (g : ℕ)
    (cuts : CofinalCartierRows K (I.classes g 1).integral
      ((I.classes g 1).psi 0) (I.classes g 1).kappa₁ (dimension g 1)) :
    ∃ N : OnePointNefRealization.{0} P g, N.realization = I := by
  let B := I.classes g 1
  let C : NefIntersectionCalculus B :=
    { Nef := twoClassCone (B.psi 0) B.kappa₁
      teissier := cuts.teissier }
  refine ⟨⟨I, C, ?_, ?_⟩, rfl⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, by simp [B]⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, by simp [B]⟩

end WP.NefFoundations

namespace WP.External.TopPairing
open Set MeasureTheory WP.NefFoundations

variable (D : ∀ g n, DMClasses.{0} g n)

theorem exists_common_geometry_of_cofinal_rows (h : LowAreaFibers D)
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
    (cuts : ∀ g, 2 ≤ g → CofinalCartierRows ℂ (D g 1).integral
      ((D g 1).psi 0) (D g 1).kappa₁ (dimension g 1)) (P : PsiTheory) :
    ∃ G : WeilPeterssonGeometry.{0, 0} P, G.classes = D ∧ G.Moduli = M ∧
      (∀ g n L, HEq (G.wpMeasure g n L) (μ g n L)) ∧
      (∀ g n L, wpVolume G g n L = (μ g n L univ).toReal) ∧
      ∀ g : ℕ, 2 ≤ g → ∃ N : OnePointNefRealization.{0} P g,
        N.realization = G.toIntersectionRealization := by
  obtain ⟨I, hI⟩ := realization_of_integral_tests D h hr hf hdvv P
  obtain ⟨G, hG, hM, hμ, hv⟩ := exists_wp_of_realized_integrals D h I hI μ ht h4 h1 ha
  refine ⟨G, ?_, hM, hμ, hv, ?_⟩
  · rw [hG, hI]
  intro g hg
  let B := I.classes g 1
  have hk : CofinalCartierRows ℂ B.integral (B.psi 0) B.kappa₁ (dimension g 1) := by
    unfold B
    rw [hI]
    exact cuts g hg
  obtain ⟨N, hN⟩ := actualOnePointNefOfCofinalRows I g hk
  exact ⟨N, hN.trans hG.symm⟩

end WP.External.TopPairing
