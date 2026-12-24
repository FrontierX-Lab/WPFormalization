import Papers.WP.Proof.External.Classical.ActualGeometryWithAmbientLineSystems
import Papers.WP.Proof.External.Classical.ActualCofinalRayPairings

/-! Matching the one-point nef test using only specified rays of the pairing. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory

namespace WP.NefFoundations

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]

/-- No class assignment on arbitrary inverse lines is required.
The restriction relations are used on the two generated directions. -/
def AmbientRayPairing (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∃ (W : Scheme.{0}) (q : W ⟶ Spec (CommRingCat.of K)) (_ : IsProper q) (_ : IsIntegral W)
    (J : CartierPairing A q) (r : ℝ), topologicalKrullDim W ≤ ↑d ∧
    J.integral (𝟙 W) = r • I ∧ r ≠ 0 ∧ GeneratedRay J y ∧
      ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ GeneratedRay J ((m : ℝ) • x + y)

theorem AmbientRayPairing.cuts [CharZero K] [IsAlgClosed K] [Uncountable K]
    {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ} (u : AmbientRayPairing K I x y d) :
    CofinalFiniteCuts K I x y d := by
  obtain ⟨W, q, _, _, J, r, hW, hr, hn, hy, hm⟩ := u
  exact cofinal_cuts_of_ray_restrictions hy hm hr hn hW

end WP.NefFoundations

namespace WP.External.TopPairing
open Set MeasureTheory WP.NefFoundations

variable (D : ∀ g n, DMClasses.{0} g n)

theorem exists_common_geometry_of_ray_pairings (h : LowAreaFibers D)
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
    (cuts : ∀ g, 2 ≤ g → AmbientRayPairing ℂ (D g 1).integral
      ((D g 1).psi 0) (D g 1).kappa₁ (dimension g 1)) (P : PsiTheory) :
    ∃ G : WeilPeterssonGeometry.{0, 0} P, G.classes = D ∧ G.Moduli = M ∧
      (∀ g n L, HEq (G.wpMeasure g n L) (μ g n L)) ∧
      (∀ g n L, wpVolume G g n L = (μ g n L univ).toReal) ∧
      ∀ g : ℕ, 2 ≤ g → ∃ N : OnePointNefRealization.{0} P g,
        N.realization = G.toIntersectionRealization := by
  let _ : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact exists_common_geometry_of_finite_cuts D h hr hf hdvv μ ht h4 h1 ha
    (fun g hg => (cuts g hg).cuts) P

end WP.External.TopPairing
