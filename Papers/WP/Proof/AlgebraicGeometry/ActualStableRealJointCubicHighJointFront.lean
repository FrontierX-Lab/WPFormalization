import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighJointGap

/-! The first two axes give exactly the padded list of the two orders. -/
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

theorem high_axis_degrees (htu : t ≠ u) (hu : u.val = 0) (ht : t.val = 1)
    (p q : ℕ) :
    List.ofFn (axisDegrees (HighCap.axes htu) ![p,q]) =
      p :: q :: List.replicate (n - 2) 0 := by
  obtain _ | _ | m := n
  · omega
  · omega
  let e := HighCap.axes htu
  have h₀ : e 0 = 0 := Fin.ext hu
  have h₁ : e 1 = Fin.succ 0 := Fin.ext ht
  have he (i : Fin 2) : axisDegrees e ![p,q] (e i) = ![p,q] i :=
    e.injective.extend_apply ![p,q] 0 i
  have h₂ : (fun i : Fin m => axisDegrees e ![p,q] i.succ.succ) = fun _ => 0 := by
    funext i
    have h : ¬∃ j, e j = i.succ.succ := by
      rintro ⟨j,hj⟩
      fin_cases j
      · exact Fin.succ_ne_zero _ (hj.symm.trans h₀)
      · exact Fin.succ_ne_zero _ (Fin.succ_injective _ (hj.symm.trans h₁))
    rw [axisDegrees, Function.extend_apply' _ _ _ h, Pi.zero_apply]
  have hp := he 0
  have hq := he 1
  rw [h₀] at hp
  rw [h₁] at hq
  change List.ofFn (axisDegrees e ![p,q]) = _
  rw [List.ofFn_succ,List.ofFn_succ,hp,hq,h₂,List.ofFn_const]
  rfl

include hg in
theorem high_front_gap (htu : t ≠ u) (hu : u.val = 0) (ht : t.val = 1)
    (K : Drop.MeasuredCut hr u.succ a) (hN : GoodPotential (stable_succ hr) K.N)
    (P : PsiTheory) (p q : ℕ) :
    Tendsto (fun s : ℝ => boxMoment (boundaryValue g n) (HighCap.axes htu)
        ![p,q] ![s,s ^ 2] - K.pairHighBase (JointCap.swapFresh n) t.succ p q s)
      (𝓝[>] 0) (𝓝 (if p + q ≤ WP.dimension g n then
        (-1 : ℝ) ^ (p + q) * ((2 * Real.pi ^ 2) ^ (WP.dimension g n - (p + q)) *
          mixedGap P g (p :: q :: List.replicate (n - 2) 0)
            (WP.dimension g n - (p + q))) else 0)) := by
  have h := high_joint_gap hg htu K hN P p q
  rw [high_axis_degrees htu hu ht] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
