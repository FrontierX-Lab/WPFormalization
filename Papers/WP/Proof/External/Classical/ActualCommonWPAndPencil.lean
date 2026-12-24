import Papers.WP.Proof.External.Classical.ActualWPGeometryOfSeams
import Papers.WP.Proof.External.Classical.ActualOnePointNefForFamily

/-! One common realization, with the actual measured spaces kept fixed. -/

noncomputable section
set_option autoImplicit false
namespace WP.External.TopPairing
open Set MeasureTheory WP.NefFoundations

private theorem realization_ext {P : PsiTheory} (I J : IntersectionRealization.{0} P)
    (e : I.classes = J.classes) : I = J := by
  cases I
  cases J
  cases e
  rfl

variable (D : ∀ g n, DMClasses.{0} g n)

/-- The measure family, the intersection realization and every one-point
calculus use exactly the same classes and the same integral. Only strictly
positive integral pencils on that family need geometric cuts. -/
theorem exists_wpGeometry_and_pencil_realizations (h : LowAreaFibers D)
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
    (hh : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) → 2 ≤ dimension g n →
      let C := D g n
      μ g n L univ ≠ ⊤ ∧
      (μ g n L univ).toReal = C.integral ((C.wpClass + ∑ i, (L i ^ 2 / 2) • C.psi i) ^
        dimension g n) / (dimension g n).factorial)
    (cuts : ∀ g, 2 ≤ g → IntegralPencilCuts ℂ (D g 1).integral
      ((D g 1).psi 0) (D g 1).kappa₁ (dimension g 1)) (P : PsiTheory) :
    ∃ G : WeilPeterssonGeometry.{0, 0} P, G.classes = D ∧ G.Moduli = M ∧
      (∀ g n L, HEq (G.wpMeasure g n L) (μ g n L)) ∧
      (∀ g n L, wpVolume G g n L = (μ g n L univ).toReal) ∧
      ∀ g : ℕ, 2 ≤ g → ∃ N : OnePointNefRealization.{0} P g,
        N.realization = G.toIntersectionRealization := by
  obtain ⟨G, hD, hM, hμ, hv⟩ :=
    exists_wpGeometry_of_seam_comparison D h hr hf hdvv μ ht h4 h1 hh P
  refine ⟨G, hD, hM, hμ, hv, ?_⟩
  obtain ⟨I, hI, hN⟩ := simultaneous_onePointNef_of_integral_cuts D h hr hf hdvv cuts P
  have he : I = G.toIntersectionRealization := realization_ext _ _ (hI.trans hD.symm)
  intro g hg
  obtain ⟨N, hn⟩ := hN g hg
  exact ⟨N, hn.trans he⟩

end WP.External.TopPairing
