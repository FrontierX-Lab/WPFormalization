import Mathlib.Analysis.Real.Cardinality
import Papers.WP.Proof.External.Classical.ActualPencilFlagFromGeneratedCharts
import Papers.WP.Proof.External.Classical.ActualGeometryWithCofinalFlags

/-! Passage from actual line systems to the common one-point realization. -/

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

variable {J : CartierPairing A q} {x y : A} {I : A →ₗ[ℝ] ℝ} {r : ℝ}
  [CharZero K] [IsAlgClosed K] [Uncountable K]


/-- Only ambient geometry remains in the flag input. Every nonzero
intermediate test has a flag for every exponent of the first line. -/
def AmbientLineSystems (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∃ (W : Scheme.{0}) (q : W ⟶ Spec (CommRingCat.of K)) (_ : IsProper q) (_ : IsIntegral W)
    (J : CartierPairing A q) (C : InverseLineClasses J) (L M : W.Modules) (r : ℝ),
    topologicalKrullDim W ≤ ↑d ∧ HasSectionCover L ∧ HasGeneratedCharts q M ∧
    C.classOf L = x ∧ C.classOf M = y ∧ J.integral (𝟙 W) = r • I ∧ r ≠ 0

theorem AmbientLineSystems.flags {d : ℕ} (u : AmbientLineSystems K I x y d) :
    CofinalPencilFlags K I x y d := by
  obtain ⟨W, q, _, _, J, C, L, M, r, hW, hl, hm, hL, hM, hr, hr'⟩ := u
  exact ⟨W, q, inferInstance, J, C, L, M, r, hl.frames, hm.cover.frames, hL, hM, hr, hr',
    fun N => ⟨N, le_rfl, fun _ hk hd hz =>
      PencilFlagAt.of_generated_charts C hl hm hL hM hr hr' hW hk hd hz⟩⟩

end WP.NefFoundations

namespace WP.External.TopPairing
open Set MeasureTheory WP.NefFoundations

variable (D : ∀ g n, DMClasses.{0} g n)

theorem exists_common_geometry_of_ambient_line_systems (h : LowAreaFibers D)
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
    (cuts : ∀ g, 2 ≤ g → AmbientLineSystems ℂ (D g 1).integral
      ((D g 1).psi 0) (D g 1).kappa₁ (dimension g 1)) (P : PsiTheory) :
    ∃ G : WeilPeterssonGeometry.{0, 0} P, G.classes = D ∧ G.Moduli = M ∧
      (∀ g n L, HEq (G.wpMeasure g n L) (μ g n L)) ∧
      (∀ g n L, wpVolume G g n L = (μ g n L univ).toReal) ∧
      ∀ g : ℕ, 2 ≤ g → ∃ N : OnePointNefRealization.{0} P g,
        N.realization = G.toIntersectionRealization := by
  let _ : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact exists_common_geometry_of_cofinal_flags D h hr hf hdvv μ ht h4 h1 ha
    (fun g hg => (cuts g hg).flags) P

end WP.External.TopPairing
