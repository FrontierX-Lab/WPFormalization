import Papers.WP.Proof.External.Classical.ActualGeometryWithRayPairings
import Papers.WP.Proof.External.Classical.ActualAmbientLeadingCuts

/-! Finite comparison in the one-point dimension is sufficient for the
cofinal tests in the common geometric realization. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback


namespace WP.NefFoundations

open NativeCuts WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.ModuleHomSheaf.UnitPullback
variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]

/-- For each cofinal direction the finitely many mixed top differences share a scale. -/
def AmbientTwistModel (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∃ (W : Scheme.{0}) (q : W ⟶ Spec (CommRingCat.of K)) (_ : IsProper q) (_ : IsIntegral W),
    topologicalKrullDim W ≤ ↑d ∧
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ (P L M : W.Modules) (n : ℕ) (r : ℝ),
      HasUnitFrames P ∧ HasGeneratedCharts q L ∧ HasGeneratedCharts q M ∧
      Module.Finite K (globalSpace q ((powerStep P n).obj (unit W))) ∧
      Bivariate.AmbientVanish q P L M n d ∧ r ≠ 0 ∧
        ∀ i, i ≤ d →
          Bivariate.diff (Bivariate.ranks q P L M n) (d - i) i =
            r * I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)

theorem AmbientTwistModel.cuts [CharZero K] [IsAlgClosed K] [Uncountable K]
    {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ} (u : AmbientTwistModel K I x y d) :
    CofinalFiniteCuts K I x y d := by
  obtain ⟨W, q, _, _, hW, ht⟩ := u
  exact Bivariate.cofinal_ambient_cuts (q := q) hW ht

end WP.NefFoundations

namespace WP.External.TopPairing
open Set MeasureTheory WP.NefFoundations

variable (D : ∀ g n, DMClasses.{0} g n)

theorem exists_common_geometry_of_ambient_twists (h : LowAreaFibers D)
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
    (cuts : ∀ g, 2 ≤ g → AmbientTwistModel ℂ (D g 1).integral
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
