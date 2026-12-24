import Papers.WP.Proof.External.Classical.ActualOrientedLocalGeometry
import Papers.WP.Proof.External.Classical.ActualCommonGeometryFromLocalDensities

/-! Oriented quotient charts and local gauge laws suffice for a simultaneous realization
on the prescribed spaces in all stable dimensions. -/

noncomputable section
set_option autoImplicit false
namespace WP.External.TopPairing
open Set MeasureTheory WP.NefFoundations

variable (D : ∀ g n, DMClasses.{0} g n)

/-- The measure family, the intersection realization and every one-point
calculus use exactly the same classes and the same integral. Only strictly
positive integral pencils on that family need geometric cuts. -/
theorem exists_common_geometry_of_oriented_charts (h : LowAreaFibers D)
    (hr : ∀ g n, Stable g n → 2 ≤ dimension g n → ∀ σ : Equiv.Perm (Fin n),
      ∃ f : (D g n).Carrier →+* (D g n).Carrier,
        (∀ a, (D g n).integral (f a) = (D g n).integral a) ∧
        ∀ i, f ((D g n).psi i) = (D g n).psi (σ i))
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
  exact exists_common_geometry_of_local_densities D h hr hf hdvv μ ht h4 h1
    (fun g n hs hd => (ha g n hs hd).measured) cuts P

end WP.External.TopPairing
