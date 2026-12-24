import Papers.WP.Proof.AlgebraicGeometry.ActualClopenLinePowerSectionExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineSectionFiniteZeroLocus

/-! Same-degree line sections on genuine disjoint clopen components assemble
into one section of the original framed power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Function

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {J : Type} [Finite J] (Y : J → Scheme.{0})
  [∀ j, IsReduced (Y j)] (f : ∀ j, Y j ⟶ X) [∀ j, IsOpenImmersion (f j)]
  {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev V (j : J) (i : ι) := f j ⁻¹ᵁ O i
private abbrev u₀ (j : J) := actualZariskiGluedLine_restrictTransition O u (f j)
private abbrev Grade (j : J) (d : ℕ) := actualZariskiLinePowerSections (V Y f O j) (u₀ Y f O u j) d

set_option maxHeartbeats 1650000 in
-- Extend each genuine section by zero and restrict the resulting finite sum.
/-- Sections of the same power on disjoint clopen components are attained
simultaneously by a section of the original power. -/
theorem exists_actualClopenLinePowerSection_of_component_sections
    (hClosed : ∀ j, IsClosed (Set.range (f j)))
    (hDisj : Pairwise (Disjoint on fun j => (f j).opensRange))
    (hCompact : ∀ j i, IsCompact (V Y f O j i : Set (Y j)))
    {d : ℕ} (s : ∀ j, Grade Y f O u j d) :
    ∃ t : actualZariskiLinePowerSections O u d,
      ∀ j, actualZariskiLinePowerSections_pullback O u (f j) d t = s j := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  choose t ht h₀ using fun j => actualClopenLinePowerSection_exists_extension (f j) (hClosed j)
    O u (s j)
  have hSupport (j : J) : actualZariskiLinePowerSections_nonvanishing O u (t j) =
      f j ''ᵁ actualZariskiLinePowerSections_nonvanishing (V Y f O j) (u₀ Y f O u j) (s j) :=
    actualClopenLinePowerSection_extension_nonvanishing (f j) (hClosed j) O u
      (s j) (t j) (ht j) (h₀ j)
  have hOther (i j : J) (hij : i ≠ j) :
      actualZariskiLinePowerSections_pullback O u (f i) d (t j) = 0 := by
    by_contra h
    obtain ⟨x, hx⟩ := actualZariskiLinePowerSections_nonvanishing_nonempty_of_nonzero
      (V Y f O i) (u₀ Y f O u i) _ (hCompact i) h
    have hx' : x ∈ f i ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O u (t j) := by
      rw [← actualZariskiLinePowerSections_nonvanishing_pullback O u (f i) (t j)]
      exact hx
    rw [hSupport j] at hx'
    have hi : f i x ∈ (f i).opensRange := ⟨x, rfl⟩
    have hj : f i x ∈ (f j).opensRange := by
      obtain ⟨y, _, hy⟩ := hx'
      exact ⟨y, hy⟩
    exact (hDisj hij).le_bot ⟨hi, hj⟩
  refine ⟨∑ j, t j, fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single i, ht i]
  · intro j _ hji
    exact hOther i j hji.symm
  · exact fun h => (h (Finset.mem_univ i)).elim

end WP.AlgebraicGeometry.MarkedCurves
