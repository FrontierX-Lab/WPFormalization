import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyStartDensity

/-! Physical gap for arbitrarily many simultaneous pairs at a common scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open Graft PairList Sweep Physical.Surgery Leading Leading.Fixed
open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open WP.V5.Local WP.V5.Local.FN OpenSmoothChartArrows
open Collision (stable_succ)
open scoped _root_.Topology
attribute [local instance] finiteType

variable {g n m : ℕ} (hg : 3 ≤ g)

variable {hr : 2 < 2 * g + (n + m)} {t : Fin (n + m)} {a : ℝ}

theorem many_joint_gap (e : Fin (m + 1) ↪ Fin n) (K : Drop.MeasuredCut hr t a)
    (hN : GoodPotential (stable_succ hr) K.N) (P : PsiTheory) (k : Fin (m + 1) → ℕ) :
    Tendsto (fun s : ℝ => boxMoment (boundaryValue g n) e k (fun _ => s) -
      manyBase hg e K k s) (𝓝[>] 0) (𝓝 (if ∑ j, k j ≤ WP.dimension g n then
        (-1 : ℝ) ^ (∑ j, k j) * ((2 * Real.pi ^ 2) ^ (WP.dimension g n - ∑ j, k j) *
          mixedGap P g (List.ofFn (axisDegrees e k)) (WP.dimension g n - ∑ j, k j))
        else 0)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt (e 0).isLt
  have h := joint_physical_gap hg hn P e (manyPairs hg e) k
    (s := fun (s : ℝ) (_ : Fin (m + 1)) => s)
    (l := 𝓝[>] (0 : ℝ)) (fun _ => tendsto_id)
  have he (s : ℝ) := (many_joint_density hg e K hN k s).2
  simp only [he] at h
  exact h

theorem many_front_gap (h : m + 1 ≤ n) (K : Drop.MeasuredCut hr t a)
    (hN : GoodPotential (stable_succ hr) K.N) (P : PsiTheory) (k : Fin (m + 1) → ℕ) :
    Tendsto (fun s : ℝ => boxMoment (boundaryValue g n) (Fin.castLEEmb h) k (fun _ => s) -
      manyBase hg (Fin.castLEEmb h) K k s) (𝓝[>] 0) (𝓝 (if ∑ j, k j ≤ WP.dimension g n then
        (-1 : ℝ) ^ (∑ j, k j) * ((2 * Real.pi ^ 2) ^ (WP.dimension g n - ∑ j, k j) *
          mixedGap P g (List.ofFn k ++ List.replicate (n - (m + 1)) 0)
            (WP.dimension g n - ∑ j, k j)) else 0)) := by
  have H := many_joint_gap hg (Fin.castLEEmb h) K hN P k
  rw [many_axis_degrees h] at H
  exact H

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
