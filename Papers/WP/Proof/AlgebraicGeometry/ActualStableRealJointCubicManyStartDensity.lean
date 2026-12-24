import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyStartPairs

/-! All simultaneous moments in a single measured chart system. -/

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

open Drop
variable {hr : 2 < 2 * g + (n + m)} {t : Fin (n + m)} {a : ℝ}
    (e : Fin (m + 1) ↪ Fin n) (K : Drop.MeasuredCut hr t a)
local notation "I₀" => Fin (Exists.choose (finite hr))
local notation "i₀" l:max => Cutoff.target (FiniteCover.piece (Drop.cover hr) l)
local notation "V" => RealModel (WP.dimension g (n + (m + 1)))

def manyDensity (k : Fin (m + 1) → ℕ) (s : ℝ) (l : I₀) (y : V) :=
  ((Drop.cover hr).normalized (arrows hr) l).realWeight y *
    ((∏ j, iteratedDeriv (k j + 1) (rise s)
      (pairMoment (manyPairs hg e (j,false)).val (manyPairs hg e (j,true)).val
        (K.projection (i₀ l) y))) * liouville (K.N.metrics.curvature 0 (i₀ l) y))

def manyBase (k : Fin (m + 1) → ℕ) (s : ℝ) :=
  ∑ l, ∫ y, manyDensity hg e K k s l y

theorem many_joint_density (hN : GoodPotential (stable_succ hr) K.N)
    (k : Fin (m + 1) → ℕ) (s : ℝ) :
    (∀ l, Integrable (manyDensity hg e K k s l)) ∧
      jointMoment (n := n) (m := m + 1) hg (manyPairs hg e) k (fun _ => s) =
        manyBase hg e K k s := by
  let f := jointTest (n := n) (m := m + 1) hg (manyPairs hg e) k (fun _ => s)
  have h := K.projection_integral hN
    (jointTest_integrable (n := n) (m := m + 1) hg (manyPairs hg e) k (fun _ => s))
  have he : K.projectedDensity f = manyDensity hg e K k s := by
    funext l y
    exact mul_left_comm (f (K.projection (i₀ l) y))
      (((Drop.cover hr).normalized (arrows hr) l).realWeight y)
      (liouville (K.N.metrics.curvature 0 (i₀ l) y))
  rw [he] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
