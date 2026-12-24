import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstData
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapDisjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityOther

/-! Collision of marks 0 and 1 with arbitrary distinct old marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology MeasureTheory

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows WP.External Physical.Weak Physical.Surgery
open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Graft PairList Drop.MeasuredCut

attribute [local instance] finiteType
variable {g n : ℕ} (hg : 3 ≤ g) {hr : 2 < 2 * g + (n + 1)}
  {i j : Fin n} {a : ℝ}
local notation "S₀" => root hg (n + 2)

def highPairs (hij : i ≠ j) : Pairs (S₀) 2 where
  toFun x := ⟨if x.2 then (if x.1 = 0 then i else j).succ.succ
    else ⟨x.1.val, by change _ < n + 2; omega⟩, rfl⟩
  inj' := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    have e := congrArg (fun z => z.val.val) h
    cases b <;> cases c <;> simp at e ⊢
    · omega
    · omega
    · omega
    split at e <;> split at e <;> omega

theorem high_joint_moment (hji : j ≠ i) (K : Drop.MeasuredCut hr i.succ a)
    (hN : GoodPotential (stable_succ hr) K.N) (p q : ℕ) (s : ℝ) :
    jointMoment (n := n) (m := 2) hg (highPairs hg hji.symm) ![p,q] ![s,s ^ 2] =
      K.pairHighBase (JointCap.swapFresh n) j.succ p q s := by
  have h₀ : (highPairs hg hji.symm (1,false)).val = JointCap.swapFresh n 0 := by
    rw [JointCap.swapFresh,Equiv.swap_apply_left]
    rfl
  have h₁ : (highPairs hg hji.symm (1,true)).val = JointCap.swapFresh n j.succ.succ := by
    rw [JointCap.swapFresh,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))]
    rfl
  exact (joint_density_other hg K hN (highPairs hg hji.symm) (JointCap.swapFresh n)
    j.succ rfl rfl h₀ h₁ ![p,q] ![s,s ^ 2]).2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
