import Papers.WP.Proof.External.Classical.ActualGeometryWithRayPairings
import Papers.WP.Proof.External.Classical.ActualDualHilbertWithoutTopSign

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

/-- A single Hilbert comparison with two inverse lines fixes all directions. -/
def DualLineModel (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∃ (W : Scheme.{0}) (q : W ⟶ Spec (CommRingCat.of K)) (_ : IsProper q) (_ : IsIntegral W),
    ∃ (L M : W.Modules) (J : ℕ → A →ₗ[ℝ] ℝ) (a : ℝ),
      topologicalKrullDim W ≤ ↑d ∧ HasUnitFrames L ∧ HasUnitFrames M ∧
      Bivariate.DualHilbert q L M J x y d ∧ J d = a • I ∧ a ≠ 0 ∧
      Bivariate.GeneratedPower q M ∧ ∀ N : ℕ, ∃ m s : ℕ, N ≤ m ∧ 0 < s ∧
        HasGeneratedCharts q (Bivariate.ray L M m s)

theorem DualLineModel.cuts [CharZero K] [IsAlgClosed K] [Uncountable K]
    {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ} (u : DualLineModel K I x y d) :
    CofinalFiniteCuts K I x y d := by
  obtain ⟨W, q, _, _, L, M, J, a, hW, hl, hm, h, ht, ha, hg, hr⟩ := u
  exact h.cofinal_of_generated ht ha hl hm hW hg hr

end WP.NefFoundations

namespace WP.External.TopPairing
open Set MeasureTheory WP.NefFoundations

variable (D : ∀ g n, DMClasses.{0} g n)

theorem exists_common_geometry_of_dual_lines (h : LowAreaFibers D)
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
    (cuts : ∀ g, 2 ≤ g → DualLineModel ℂ (D g 1).integral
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
