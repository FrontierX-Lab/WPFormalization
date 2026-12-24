import Papers.WP.Proof.External.Classical.ActualLowSeamMassBounds
import Papers.WP.Proof.Local.WeilPetersson.ShiftedCohomologicalVolume

/-! Realize the frozen WP interface on exactly the given family of measures.
Only positive-dimensional targets enter the supplied pushforwards.
The shifted comparison is needed separately above dimension one. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing
open Set MeasureTheory

variable (D : ∀ g n, DMClasses.{0} g n)

/-- Retain the supplied spaces, measures and classes. No volume polynomial is
an input. Low-dimensional volumes use the marked orbit identities. -/
theorem exists_wpGeometry_of_seam_comparison (h : LowAreaFibers D)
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
    (P : PsiTheory) :
    ∃ G : WeilPeterssonGeometry.{0, 0} P, G.classes = D ∧ G.Moduli = M ∧
      (∀ g n L, HEq (G.wpMeasure g n L) (μ g n L)) ∧
      ∀ g n L, wpVolume G g n L = (μ g n L univ).toReal := by
  obtain ⟨I, hI⟩ := realization_of_area_partitions D h hr hf hdvv P
  have finite (g n : ℕ) (L : Fin n → ℝ) (hs : Stable g n) (hL : ∀ i, 0 ≤ L i) :
      μ g n L univ ≠ ⊤ := by
    rcases Nat.lt_or_ge (dimension g n) 2 with hd | hd
    · exact (low_seam_mass_bounds μ ht h4 h1 g n L hs hL (by omega)).2
    · exact (hh g n L hs hL hd).1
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
      · exact (hh g n L hs hL hd).2 }
  exact ⟨G, hI, rfl, fun _ _ _ => HEq.rfl, fun _ _ _ => rfl⟩

end WP.External.TopPairing
