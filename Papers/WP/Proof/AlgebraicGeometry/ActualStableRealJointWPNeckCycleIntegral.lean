import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleBump

/-! Continuity of parameter integrals over one finite period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


theorem integral_continuousOn {Z E : Type} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ} (hk : 0 ≤ k)
    {U : Set Z} {F : Z × ℝ → E}
    (h : ∀ z ∈ U, ∀ t ∈ uIcc 0 k, ContinuousAt F (z, t)) :
    ContinuousOn (fun z => ∫ s in (0 : ℝ)..k, F (z,s)) U := by
  let r := fun t : ℝ => max 0 (min t k)
  have hr (s) : r s ∈ uIcc 0 k := by
    rw [uIcc_of_le hk]
    exact ⟨le_max_left _ _,max_le hk (min_le_right _ _)⟩
  let G := fun z : U => fun t => F (z.val,r t)
  have hg : Continuous (uncurry G) := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    exact (h w.1.val w.1.property _ (hr w.2)).comp
      (f := fun u : U × ℝ => (u.1.val,r u.2)) (by unfold r; fun_prop)
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hg 0 k).congr ?_
  intro z
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hk] at ht
  simp only [G,r,min_eq_left ht.2,max_eq_right ht.1]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
