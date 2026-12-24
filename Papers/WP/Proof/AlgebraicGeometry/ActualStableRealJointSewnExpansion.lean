import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingOrderedSewing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPeriodExpansion

/-! Ordered sewing and nodal extension leave only the measured period comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open WP.Analysis.DifferentialPolynomials WP.HigherOrder WP.V5.Task2.HigherOrder

theorem nodal_iff_period : NodalComparison ↔ PeriodComparison :=
  ⟨fun h => (nodal_iff.mp h).2, fun h => nodal_iff.mpr ⟨Leading.ordered_sewing,h⟩⟩

theorem PeriodComparison.common (h : PeriodComparison) :
    topologicalPsiTheory.psi = geometricPsi ∧
    ∃ G : WeilPeterssonGeometry.{0,0} topologicalPsiTheory,
      OnJointAtlas G.classes ∧ G.Moduli = actualWPModuli ∧
      (∀ r s L, HEq (G.wpMeasure r s L) (actualWPModuliMeasure r s L)) ∧
      cuspVolume G = measuredCusp ∧
      ∀ (r s : ℕ) (hs : WP.Stable r s),
        (∀ (m : ℕ) (d : Fin s → ℕ), mixedIntegral (G.classes r s) m d = actualMixed hs m d) ∧
        ∀ (L : Fin s → ℝ) (hL : ∀ i, 0 ≤ L i),
          wpVolume G r s L = (actualWPStableMeasure r s hs L hL Set.univ).toReal :=
  (nodal_iff_period.mpr h).common

theorem PeriodComparison.absolute_on_measured_cusps (p : PeriodComparison) :
    ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      (∀ g K : ℕ, g₀ ≤ g → (K : ℝ) ≤ c * (2 * (g : ℝ) - 1) → ∀ n : ℕ,
        |measuredCusp g n / leadingVolume g n -
          ∑ j ∈ Finset.range (K + 1),
            absoluteCoefficient topologicalPsiTheory j g n / (2 * (g : ℝ) - 1) ^ j| ≤
            C * B ^ (K + 1) * ((K + 1).factorial : ℝ) / (2 * (g : ℝ) - 1) ^ (K + 1)) ∧
      (∀ g : ℕ, g₀ ≤ g → ∀ j n : ℕ,
        |absoluteCoefficient topologicalPsiTheory j g n| ≤ C * B ^ j * (j.factorial : ℝ)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
        |measuredCusp g n / leadingVolume g n - 1| ≤ C' / (g : ℝ)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
          |measuredCusp g n / leadingVolume g n -
            ∑ j ∈ Finset.range (⌊c' * (2 * (g : ℝ) - 1)⌋₊ + 1),
              absoluteCoefficient topologicalPsiTheory j g n / (2 * (g : ℝ) - 1) ^ j| ≤
                C' * Real.exp (-a * (g : ℝ))) :=
  expansion_from_periods Leading.ordered_sewing p

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
