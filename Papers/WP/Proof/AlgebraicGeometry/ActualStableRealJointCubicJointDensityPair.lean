import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityMoment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMass

/-! On the drop cover the second physical reading multiplies the first base density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology MeasureTheory

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows WP.External Weak Physical.Surgery

namespace Drop.MeasuredCut

attribute [local instance] finiteType
variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "V" => RealModel (WP.dimension g (n + 1))
local notation "C" => Fin (Exists.choose (finite hr))
local notation "i₀" l:max => Cutoff.target (FiniteCover.piece (cover hr) l)

def pairDensity (p q : Fin (n + 1)) (f h : ℝ → ℝ) (l : C) (y : V) :=
  h (pairMoment p q (K.projection (i₀ l) y)) * K.baseDensity f l y

theorem pairDensity_eq (p q : Fin (n + 1)) (f h : ℝ → ℝ) (l : C) (y : V) :
    K.pairDensity p q f h l y =
      ((cover hr).normalized (arrows hr) l).realWeight y *
        (f (K.moment (i₀ l) y) * h (pairMoment p q (K.projection (i₀ l) y)) *
          liouville (K.N.metrics.curvature 0 (i₀ l) y)) := by
  have he (a b c d : ℝ) : b * (a * (c * d)) = c * (a * b * d) := by ring
  exact he (f (K.moment (i₀ l) y)) (h (pairMoment p q (K.projection (i₀ l) y)))
    (((cover hr).normalized (arrows hr) l).realWeight y)
    (liouville (K.N.metrics.curvature 0 (i₀ l) y))

end Drop.MeasuredCut

namespace Sparse.Cubic

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Graft PairList Drop.MeasuredCut

variable {g n : ℕ} (hg : 3 ≤ g) {hr : 2 < 2 * g + (n + 1)}
  {t : Fin (n + 1)} {a : ℝ}
local notation "S₀" => root hg (n + 2)

theorem joint_density_at (K : Drop.MeasuredCut hr t a)
    (hN : GoodPotential (stable_succ hr) K.N) (A : Pairs (S₀) 2)
    (h₀ : (A (0, false)).val = (0 : Fin (n + 2))) (h₁ : (A (0, true)).val = t.succ)
    (k : Fin 2 → ℕ) (s : Fin 2 → ℝ) :
    let d := K.pairDensity (A (1, false)).val (A (1, true)).val
      (iteratedDeriv (k 0 + 1) (rise (s 0))) (iteratedDeriv (k 1 + 1) (rise (s 1)))
    (∀ l, Integrable (d l)) ∧
      jointMoment (n := n) (m := 2) hg A k s = ∑ l, ∫ y, d l y := by
  intro d
  have he : K.projectedDensity (jointTest (n := n) (m := 2) hg A k s) = d := by
    funext l y
    rw [projectedDensity, jointTest, Fin.prod_univ_two, h₀, h₁, mul_comm _ (iteratedDeriv _ _ _),
      mul_assoc]
    rfl
  have h := joint_moment_density hg K hN A k s
  rw [he] at h
  exact h

end Sparse.Cubic

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
