import Papers.WP.Proof.External.Classical.ActualRealizationFromIntegratedTests

/-! One common realization without a separate Gysin map or perfect-pairing input. -/

noncomputable section
set_option autoImplicit false
namespace WP.External.TopPairing
open Set MeasureTheory WP.NefFoundations

variable (D : ∀ g n, DMClasses.{0} g n)

/-- Use integral tests, geometric chart changes and local densities to construct
the shared realization on all specified measure spaces. -/
theorem exists_common_geometry_of_integral_tests (h : LowAreaFibers D)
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
    (cuts : ∀ g, 2 ≤ g → IntegralPencilCuts ℂ (D g 1).integral
      ((D g 1).psi 0) (D g 1).kappa₁ (dimension g 1)) (P : PsiTheory) :
    ∃ G : WeilPeterssonGeometry.{0, 0} P, G.classes = D ∧ G.Moduli = M ∧
      (∀ g n L, HEq (G.wpMeasure g n L) (μ g n L)) ∧
      (∀ g n L, wpVolume G g n L = (μ g n L univ).toReal) ∧
      ∀ g : ℕ, 2 ≤ g → ∃ N : OnePointNefRealization.{0} P g,
        N.realization = G.toIntersectionRealization := by
  obtain ⟨I, hI⟩ := realization_of_integral_tests D h hr hf hdvv P
  have finite (g n : ℕ) (L : Fin n → ℝ) (hs : Stable g n) (hL : ∀ i, 0 ≤ L i) :
      μ g n L univ ≠ ⊤ := by
    rcases Nat.lt_or_ge (dimension g n) 2 with hd | hd
    · exact (low_seam_mass_bounds μ ht h4 h1 g n L hs hL (by omega)).2
    · exact ((ha g n hs hd).measured.mass L hL).1
  let G : WeilPeterssonGeometry.{0, 0} P := {
    toIntersectionRealization := I
    Moduli := M
    wpMeasure := μ
    finite_volume := finite
    volume_polynomial := by
      intro g n L hs hL
      rw [hI, ← physical_shifted_class_integral_eq_boundary_polynomial (D g n) hs L]
      rcases Nat.lt_or_ge (dimension g n) 2 with hd | hd
      · exact low_shifted_mass_of_seams D h μ ht h4 h1 g n L hs hL (by omega)
      · exact ((ha g n hs hd).measured.mass L hL).2 }
  refine ⟨G, hI, rfl, fun _ _ _ => HEq.rfl, fun _ _ _ => rfl, ?_⟩
  intro g hg
  let B := I.classes g 1
  have hk : IntegralPencilCuts ℂ B.integral (B.psi 0) B.kappa₁ (dimension g 1) := by
    unfold B
    rw [hI]
    exact cuts g hg
  refine ⟨⟨I, integralPencilNefCalculus B (B.psi 0) B.kappa₁ hk, ?_, ?_⟩, rfl⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, by simp [B]⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, by simp [B]⟩

end WP.External.TopPairing
