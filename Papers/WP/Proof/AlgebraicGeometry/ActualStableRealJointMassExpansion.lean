import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSewnExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMassGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Specialize the measured main theorem without an atlas comparison premise. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading

open WP.HigherOrder WP.V5.Task2.HigherOrder
open Filter
open scoped _root_.Topology

theorem comparison_iff :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔
      MassIdentity ∧ CuspLimit ∧ ClosedPairing := by
  refine ⟨fun p => ⟨fun g n _ hs L hL => p g n L hs (fun j => (hL j).le),?_,?_⟩,
    fun ⟨h,c,z⟩ => h.full c z⟩
  · intro g n _ hs L hL _
    rw [p g n L hs hL]
    refine (value_limit L).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (p g n _ hs (fun i => (add_pos_of_nonneg_of_pos (hL i) ht).le)).symm
  intro g hg
  have hs : WP.Stable g 0 := by unfold WP.Stable; omega
  exact (p g 0 0 hs (fun _ => le_rfl)).trans (closed_value g hs)

theorem Leading.MassIdentity.expansion (h : MassIdentity) (c : CuspLimit)
    (z : ClosedPairing) :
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
  WP.V5.Task2.HigherOrder.absolute_expansion topologicalPsiTheory
    (h.geometry c z topologicalPsiTheory)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
