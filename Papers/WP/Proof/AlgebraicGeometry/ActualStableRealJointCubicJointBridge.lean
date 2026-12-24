import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointTwo

/-! State the remaining fifth-genus test entirely on the original measured space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

open Set

def fifthPairVanishing : Prop :=
  Tendsto (fun s : ℝ => boxMoment (boundaryValue 5 2) (Function.Embedding.refl _)
        (fun _ => 1) (twoScales s) -
      jointMoment (g := 5) (n := 2) (by decide) fifthPairs (fun _ => 1) (twoScales s))
      (𝓝[>] 0) (𝓝 0)

theorem fifth_pair_vanishing_iff :
    fifthPairVanishing ↔ mixedGap topologicalPsiTheory 5 [1,1] 12 = 0 := by
  constructor
  · intro h
    have he := tendsto_nhds_unique fifth_pair_limit h
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  intro hf
  have he := fifth_pair_limit
  rw [hf,mul_zero] at he
  exact he

theorem geometric_dvv_iff_pairs :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
    fifthPairVanishing ∧ ∀ g : ℕ, 6 ≤ g → Slope.MixedTests g := by
  rw [fifth_pair_vanishing_iff, geometric_dvv_iff_six]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
