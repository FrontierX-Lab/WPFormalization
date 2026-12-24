import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMassTheory
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Recover all labelled zero-length strata by radial convergence from the open cone. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading

open Filter
open scoped _root_.Topology

def boundaryValue (g n : ℕ) (L : Fin n → ℝ) : ℝ :=
  ∑ d ∈ WP.degreeTuples g n, geometricBracket (cohomologyData g n) d *
    ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)

def outward {n : ℕ} (L : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := fun i => L i + t

theorem value_limit {g n : ℕ} (L : Fin n → ℝ) :
    Tendsto (fun t => boundaryValue g n (outward L t)) (𝓝[>] 0)
      (𝓝 (boundaryValue g n L)) := by
  have hc : Continuous (fun t => boundaryValue g n (outward L t)) := by
    unfold boundaryValue outward
    fun_prop
  have eq : outward L 0 = L := funext fun _ => add_zero _
  have h := hc.continuousAt (x := 0) |>.tendsto
  rw [eq] at h
  exact h.mono_left nhdsWithin_le_nhds

def CuspLimit : Prop :=
  ∀ (g n : ℕ), 0 < n → WP.Stable g n → ∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
    (∃ i, L i = 0) →
    Tendsto (fun t => (actualWPModuliMeasure g n (outward L t) Set.univ).toReal)
      (𝓝[>] 0) (𝓝 (actualWPModuliMeasure g n L Set.univ).toReal)

theorem Leading.MassIdentity.labelled (h : MassIdentity) (c : CuspLimit)
    {g n : ℕ} (hn : 0 < n) (hs : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L := by
  by_cases hz : ∃ i, L i = 0
  · apply tendsto_nhds_unique (c g n hn hs L hL hz)
    refine (value_limit L).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h g n hn hs _ (fun i => add_pos_of_nonneg_of_pos (hL i) ht)).symm
  exact h g n hn hs L (fun i => lt_of_le_of_ne (hL i) (fun e => hz ⟨i,e.symm⟩))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
