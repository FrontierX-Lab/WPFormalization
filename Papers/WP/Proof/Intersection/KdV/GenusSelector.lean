import Papers.WP.Proof.Intersection.KdV.GenusKdV.Bookkeeping

/-! Genus selection for an arbitrary stable-dimension-supported correlator.
The labels remain signed integers and the genus sum is the original finite sum. -/

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- Keep the coefficient in exactly its stable genus and dimension. -/
def genusPart (C : List ℤ → ℝ) (g : ℕ) (L : List ℤ) : ℝ :=
  if WP.Stable g L.length ∧ L.sum = 3 * (g : ℤ) - 3 + L.length then C L else 0

@[simp] theorem genusPart_of_zero (C : List ℤ → ℝ) (g : ℕ) (L : List ℤ)
    (h : C L = 0) : genusPart C g L = 0 := by
  simp [genusPart, h]

/-- Dimension uniquely identifies a nonzero stable coefficient; stability is
derived from the support condition rather than added to the statement. -/
theorem genusPart_eq_of_dimension (C : List ℤ → ℝ)
    (hSupport : ∀ L, C L ≠ 0 → hasStableGenus L) (g : ℕ) (L : List ℤ)
    (hdim : L.sum = 3 * (g : ℤ) - 3 + L.length) : genusPart C g L = C L := by
  by_cases hz : C L = 0
  · simp [genusPart, hz]
  · obtain ⟨g', hs, hd⟩ := hSupport L hz
    have hg : g' = g := by omega
    subst g'
    exact ite_eq_left ⟨hs, hdim⟩

/-- A coefficient cannot survive selection in two different genera. -/
theorem genusPart_eq_zero_of_dimension_ne (C : List ℤ → ℝ) (g j : ℕ)
    (L : List ℤ) (hdim : L.sum = 3 * (g : ℤ) - 3 + L.length)
    (hneq : j ≠ g) : genusPart C j L = 0 := by
  apply ite_eq_right
  intro h
  exact hneq (by omega)

/-- The dimension equation forces the two actual stable genera to sum to `g`.
This includes genus zero, empty lists, and arbitrary signed labels. -/
theorem genusPart_sum_product (C : List ℤ → ℝ)
    (hSupport : ∀ L, C L ≠ 0 → hasStableGenus L) (g : ℕ) (A B : List ℤ)
    (hdim : A.sum + B.sum = 3 * (g : ℤ) - 6 + A.length + B.length) :
    C A * C B = ∑ j ∈ Finset.range (g + 1),
      genusPart C j A * genusPart C (g - j) B := by
  by_cases hA : C A = 0
  · simp [hA]
  by_cases hB : C B = 0
  · simp [hB]
  obtain ⟨gA, _, hdA⟩ := hSupport A hA
  obtain ⟨gB, _, hdB⟩ := hSupport B hB
  have hg : gA + gB = g := by omega
  have hsub : g - gA = gB := by omega
  rw [Finset.sum_eq_single gA]
  · rw [hsub, genusPart_eq_of_dimension C hSupport gA A hdA,
      genusPart_eq_of_dimension C hSupport gB B hdB]
  · intro j _ hne
    rw [genusPart_eq_zero_of_dimension_ne C gA j A hdA hne, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- A negative genus dimension cannot support a nonzero stable coefficient. -/
theorem eq_zero_of_negative_genus_dimension (C : List ℤ → ℝ)
    (hSupport : ∀ L, C L ≠ 0 → hasStableGenus L) (L : List ℤ)
    (hdim : L.sum = -6 + L.length) : C L = 0 := by
  by_contra h
  obtain ⟨g, _, hd⟩ := hSupport L h
  omega

end WP.Analysis.DifferentialPolynomials
