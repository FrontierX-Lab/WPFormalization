import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNodalAbsolute

/-! The nodal component holds for every stable pair. The remaining inputs are geometric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External
variable {g n : ℕ}


namespace Drop.Extension

theorem actual_local_test (hs : WP.Stable g n) : LocalTest hs := by
  apply local_of_flat hs
  intro hd
  exact ⟨_, sparse_nodes hs, fun m hf V hV =>
    across_readings hs m hf hV (readings_actual hs hd m hf V hV)⟩

end Drop.Extension

def PeriodComparison : Prop :=
  ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    ∀ hL : ∀ i, 0 ≤ L i, 0 < WP.dimension g n →
      Physical.Holonomy.Goldman.Periods.MeasuredComparison hs L hL

theorem nodal_iff : NodalComparison ↔ Leading.OrderedSewing ∧ PeriodComparison :=
  ⟨fun h => h.2, fun h => ⟨fun _ _ hs => Drop.Extension.actual_local_test hs, h⟩⟩

open WP.Analysis.DifferentialPolynomials WP.HigherOrder WP.V5.Task2.HigherOrder

theorem expansion_from_periods (s : Leading.OrderedSewing) (p : PeriodComparison) :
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
  (nodal_iff.mpr ⟨s,p⟩).absolute_on_measured_cusps

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
