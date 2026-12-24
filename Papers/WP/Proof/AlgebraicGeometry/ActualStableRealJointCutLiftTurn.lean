import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnChart

/-! A full-rank coordinate map lifts each physical twist through a local inverse. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery


theorem lift_turn {f : V → V} {x : V} (hc : ContDiffAt ℝ 1 f x)
    (hn : (fderiv ℝ f x).det ≠ 0) (i : Fin d) :
    ∃ (τ : V) (c : ℝ → V), c 0 = x ∧ HasDerivAt c τ 0 ∧
      (∀ᶠ t in 𝓝 0, f (c t) = linearTurn (generatorAt i) t (f x)) ∧
      fderiv ℝ f x τ = generatorAt i (f x) := by
  let A := (LinearMap.equivOfDetNeZero (fderiv ℝ f x).toLinearMap hn).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f (A : V →L[ℝ] V) x := hc.hasStrictFDerivAt one_ne_zero
  let z := fun t => linearTurn (generatorAt i) t (f x)
  have hz : z 0 = f x := by simp [z, turn_read]
  have h := turn_deriv (generatorAt i) (f x)
  let g := hd.localInverse f A x
  have hg : HasFDerivAt g (A.symm : V →L[ℝ] V) (z 0) := by
    rw [hz]
    exact hd.to_localInverse.hasFDerivAt
  refine ⟨A.symm (generatorAt i (f x)), g ∘ z, ?_, hg.comp_hasDerivAt 0 h, ?_,
    A.apply_symm_apply _⟩
  · rw [Function.comp_apply, hz]
    exact hd.localInverse_apply_image
  have ht : Tendsto z (𝓝 0) (𝓝 (f x)) := by
    simpa only [hz] using (show Tendsto z (𝓝 0) (𝓝 (z 0)) from h.continuousAt)
  exact ht.eventually hd.eventually_right_inverse

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
