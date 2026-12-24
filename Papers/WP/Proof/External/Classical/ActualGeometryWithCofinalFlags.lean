import Papers.WP.Proof.External.Classical.ActualOnePointNefFromCartierFlags
import Papers.WP.Proof.External.Classical.ActualGeometryWithFiniteCuts

/-! Use only the two inverse lines, one top normalization, and cofinally
many flags. Zero terms and arbitrary terminal tails need no flags. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory

namespace WP.NefFoundations

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]

/-- A single ambient pairing for all the tests. The flag can vary with the
particular pair of exponents, without any separate degree identifications. -/
def CofinalPencilFlags (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∃ (W : Scheme.{0}) (q : W ⟶ Spec (CommRingCat.of K)) (_ : IsProper q)
    (J : CartierPairing A q) (C : InverseLineClasses J) (L M : W.Modules) (r : ℝ),
    HasUnitFrames L ∧ HasUnitFrames M ∧ C.classOf L = x ∧ C.classOf M = y ∧
      J.integral (𝟙 W) = r • I ∧ r ≠ 0 ∧
        ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
          I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 → PencilFlagAt q L M m 1 0 1 d k

theorem CofinalPencilFlags.cuts {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ}
    (h : CofinalPencilFlags K I x y d) : CofinalFiniteCuts K I x y d := by
  obtain ⟨W, q, hq, J, C, L, M, r, hL, hM, hl, hm, hr, hn, hf⟩ := h
  intro N
  obtain ⟨m, he, hs⟩ := hf N
  refine ⟨m, he, ?_⟩
  intro k hk hd hi
  simpa only [Nat.cast_one, Nat.cast_zero, one_smul, zero_smul, zero_add] using
    (hs k hk hd hi).scaled C hL hM hl hm hr hn hk hd

end WP.NefFoundations

namespace WP.External.TopPairing
open Set MeasureTheory WP.NefFoundations

variable (D : ∀ g n, DMClasses.{0} g n)

theorem exists_common_geometry_of_cofinal_flags (h : LowAreaFibers D)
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
    (cuts : ∀ g, 2 ≤ g → CofinalPencilFlags ℂ (D g 1).integral
      ((D g 1).psi 0) (D g 1).kappa₁ (dimension g 1)) (P : PsiTheory) :
    ∃ G : WeilPeterssonGeometry.{0, 0} P, G.classes = D ∧ G.Moduli = M ∧
      (∀ g n L, HEq (G.wpMeasure g n L) (μ g n L)) ∧
      (∀ g n L, wpVolume G g n L = (μ g n L univ).toReal) ∧
      ∀ g : ℕ, 2 ≤ g → ∃ N : OnePointNefRealization.{0} P g,
        N.realization = G.toIntersectionRealization := by
  exact exists_common_geometry_of_finite_cuts D h hr hf hdvv μ ht h4 h1 ha
    (fun g hg => (cuts g hg).cuts) P

end WP.External.TopPairing
