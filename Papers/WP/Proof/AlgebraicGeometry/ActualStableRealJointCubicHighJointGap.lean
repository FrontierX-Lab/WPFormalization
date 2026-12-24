import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighJointMoment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentPhysical

/-! The two physical collars recover the defect in arbitrary orders. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open Graft PairList Sweep Physical.Surgery Leading Leading.Fixed
open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open scoped _root_.Topology

variable {g n : ℕ} (hg : 3 ≤ g) {hr : 2 < 2 * g + (n + 1)}
  {u t : Fin n} {a : ℝ}

include hg in
theorem high_joint_gap (htu : t ≠ u) (K : Drop.MeasuredCut hr u.succ a)
    (hN : GoodPotential (stable_succ hr) K.N) (P : PsiTheory) (p q : ℕ) :
    Tendsto (fun s : ℝ => boxMoment (boundaryValue g n) (HighCap.axes htu)
        ![p,q] ![s,s ^ 2] - K.pairHighBase (JointCap.swapFresh n) t.succ p q s)
      (𝓝[>] 0) (𝓝 (if p + q ≤ WP.dimension g n then
        (-1 : ℝ) ^ (p + q) * ((2 * Real.pi ^ 2) ^ (WP.dimension g n - (p + q)) *
          mixedGap P g (List.ofFn (axisDegrees (HighCap.axes htu) ![p,q]))
            (WP.dimension g n - (p + q))) else 0)) := by
  have hs (i : Fin 2) : Tendsto (fun s : ℝ => ![s,s ^ 2] i) (𝓝[>] 0) (𝓝[>] 0) := by
    fin_cases i
    · exact tendsto_id
    change Tendsto (fun s : ℝ => s ^ 2) _ _
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_right nhdsWithin_le_nhds).pow 2)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (show (0 : ℝ) < x from hx) _
  have h := joint_physical_gap hg (Nat.zero_lt_of_lt t.isLt) P (HighCap.axes htu)
    (highPairs hg htu.symm) ![p,q] hs
  simp only [Fin.sum_univ_two, high_joint_moment hg htu K hN] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
