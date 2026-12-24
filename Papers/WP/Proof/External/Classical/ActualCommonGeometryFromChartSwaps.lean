import Papers.WP.Proof.External.Classical.ActualCommonGeometryFromOrientedCharts
import Papers.WP.Proof.External.Classical.ActualRelabellingByMarkedCharts

/-! It suffices to construct geometric chart changes for transpositions of
distinct marks. For an empty list or a singleton no such chart change is needed. -/

noncomputable section
set_option autoImplicit false
namespace WP.External.TopPairing

open Set MeasureTheory WP.NefFoundations

theorem cotangent_relabelling_of_swaps {g n : ℕ} (D : DMClasses.{0} g n)
    (h : ∀ i j : Fin n, i ≠ j → MarkedChartRelabelling D (Equiv.swap i j))
    (σ : Equiv.Perm (Fin n)) :
    ∃ f : D.Carrier →+* D.Carrier, (∀ a, D.integral (f a) = D.integral a) ∧
      ∀ i, f (D.psi i) = D.psi (σ i) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨RingHom.id _, fun _ => rfl, fun _ => rfl⟩
  | swap_mul σ i j hij ih =>
    obtain ⟨f, hf, hfψ⟩ := ih
    obtain ⟨t, ht, htψ⟩ := (h i j hij).pullback
    exact ⟨t.comp f, fun a => (ht (f a)).trans (hf a),
      fun a => (congrArg t (hfψ a)).trans (htψ (σ a))⟩

variable (D : ∀ g n, DMClasses.{0} g n)

/-- Use geometric changes of chart and the local density law to construct
the shared realization on all specified measure spaces. -/
theorem exists_common_geometry_of_chart_swaps (h : LowAreaFibers D)
    (hr : ∀ g n, Stable g n → 2 ≤ dimension g n → ∀ i j : Fin n, i ≠ j →
      MarkedChartRelabelling (D g n) (Equiv.swap i j))
    (hf : ∀ g n, Stable g n → 0 < dimension g n → ForgetfulAt (D g n) (D g (n + 1)))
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
  exact exists_common_geometry_of_oriented_charts D h
    (fun g n hs hd => cotangent_relabelling_of_swaps _ (hr g n hs hd)) hf hdvv μ ht h4 h1 ha cuts P

end WP.External.TopPairing
