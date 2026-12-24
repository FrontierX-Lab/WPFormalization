import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutVariableMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutInnerDensity

/-! Rank-one wedges with a common angular factor affect the top density additively. -/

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

open WP.External.TopPairing WP.External
open ComplexEtale.Collision ComplexEtale.Collision.FibrePatch

local notation "W" => actualRealContinuousWedge

theorem one_nil (q : V →L[ℝ] ℝ) (θ : Alt d 1) :
    W 2 2 (realModelOneWedge q θ) (realModelOneWedge q θ) = 0 := by
  let e := ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
  let A : V →L[ℝ] RealModel 1 := ContinuousLinearMap.pi ![q, e.symm θ]
  let p : RealModel 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let u : RealModel 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let w := ContinuousAlternatingMap.ofSubsingleton ℝ (RealModel 1) ℝ (0 : Fin 1) u
  have he : w.compContinuousLinearMap A = θ := by
    rw [← e.apply_symm_apply θ]
    exact ContinuousAlternatingMap.ext fun _ => rfl
  have h : realModelOneWedge q θ = (realModelOneWedge p w).compContinuousLinearMap A := by
    rw [← he]
    refine ContinuousAlternatingMap.ext fun v => ?_
    change _ = realModelOneWedge p w (A ∘ v)
    rw [realModelOneWedge_apply, realModelOneWedge_apply]
    rfl
  rw [h, actualRealContinuousWedge_compContinuousLinearMap,
    realAlternatingForm_eq_zero_of_finrank_lt (show Module.finrank ℝ (RealModel 1) < 2 + 2 by
      simp [RealModel]) (W 2 2 (realModelOneWedge p w) (realModelOneWedge p w))]
  rfl

theorem one_add (q r : V →L[ℝ] ℝ) (θ : Alt d 1) :
    realModelOneWedge (q + r) θ = realModelOneWedge q θ + realModelOneWedge r θ := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [ContinuousAlternatingMap.add_apply]
  simp only [realModelOneWedge_apply, _root_.add_apply, add_smul, smul_add, Finset.sum_add_distrib]

theorem one_density (Q : Alt d 2) (q r : V →L[ℝ] ℝ) (θ : Alt d 1) :
    liouville (Q + realModelOneWedge (q + r) θ) =
      liouville (Q + realModelOneWedge q θ) +
        (liouville (Q + realModelOneWedge r θ) - liouville Q) := by
  have hp (k : ℕ) : power (Q + realModelOneWedge (q + r) θ) k =
      power (Q + realModelOneWedge q θ) k +
        (power (Q + realModelOneWedge r θ) k - power Q k) := by
    cases k with
    | zero => simp only [power, sub_self, add_zero]
    | succ k =>
      rw [power_add_nil _ _ (one_nil _ _), power_add_nil _ _ (one_nil _ _),
        power_add_nil _ _ (one_nil _ _), one_add, map_add, smul_add]
      abel
  unfold liouville
  rw [hp, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    add_div, sub_div]

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
