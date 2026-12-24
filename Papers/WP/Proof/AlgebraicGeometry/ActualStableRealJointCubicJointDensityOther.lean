import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointTwo

/-! Joint moments on a chart with a second reading transported by a permutation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology MeasureTheory

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows WP.External Weak Physical.Surgery

namespace Sparse.Cubic

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Graft PairList Drop.MeasuredCut

attribute [local instance] finiteType
variable {g n : ℕ} (hg : 3 ≤ g) {hr : 2 < 2 * g + (n + 1)}
  {t : Fin (n + 1)} {a : ℝ}
local notation "S₀" => root hg (n + 2)
local notation "i₀" l:max => Cutoff.target (FiniteCover.piece (Drop.cover hr) l)

theorem joint_density_other (K : Drop.MeasuredCut hr t a)
    (hN : GoodPotential (stable_succ hr) K.N) (A : Pairs (S₀) 2)
    (τ : Equiv.Perm (Fin (n + 2))) (u : Fin (n + 1))
    (h₀ : (A (0, false)).val = (0 : Fin (n + 2))) (h₁ : (A (0, true)).val = t.succ)
    (h₂ : (A (1, false)).val = τ 0) (h₃ : (A (1, true)).val = τ u.succ)
    (k : Fin 2 → ℕ) (s : Fin 2 → ℝ) :
    let d := fun l y => iteratedDeriv (k 1 + 1) (rise (s 1)) (K.otherMoment τ u (i₀ l) y) *
      K.baseDensity (iteratedDeriv (k 0 + 1) (rise (s 0))) l y
    (∀ l, Integrable (d l)) ∧
      jointMoment (n := n) (m := 2) hg A k s = ∑ l, ∫ y, d l y := by
  have h := joint_density_at hg K hN A h₀ h₁ k s
  rw [h₂, h₃] at h
  exact h

theorem fifth_pair_density {hr : 2 < 2 * 5 + 3} (K : Drop.MeasuredCut hr 1 a)
    (hN : GoodPotential (stable_succ hr) K.N) (s : ℝ) :
    let d := fun l y => iteratedDeriv 2 (rise (s ^ 2))
      (K.otherMoment (Equiv.swap 0 1) 2 ((Drop.cover hr).piece l).target y) *
      K.baseDensity (iteratedDeriv 2 (rise s)) l y
    (∀ l, Integrable (d l)) ∧
      jointMoment (g := 5) (n := 2) (by decide) fifthPairs (fun _ => 1) (twoScales s) =
        ∑ l, ∫ y, d l y :=
  joint_density_other (g := 5) (n := 2) (by decide) K hN fifthPairs (Equiv.swap 0 1) 2
    rfl rfl (by decide) (by decide) (fun _ => 1) (twoScales s)

end Sparse.Cubic

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
