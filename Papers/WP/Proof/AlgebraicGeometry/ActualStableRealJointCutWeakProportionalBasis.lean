import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakNormals

/-! The flux is unchanged by a correction containing the same angular one-form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem vanish_angular (q : E →L[ℝ] ℝ) (θ : Alt d 1) :
    W 1 2 θ (realModelOneWedge q θ) = 0 := by
  let e := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
  let A : E →L[ℝ] RealModel 1 := ContinuousLinearMap.pi ![q, e.symm θ]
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
  rw [h, ← he, actualRealContinuousWedge_compContinuousLinearMap,
    realAlternatingForm_eq_zero_of_finrank_lt (show Module.finrank ℝ (RealModel 1) < 1 + 2 by
      simp [RealModel]) (W 1 2 w (realModelOneWedge p w))]
  rfl


private theorem vanish_power (Q : Alt d 2) (η : Alt d 1) (j : ℕ) (β : Alt d 2)
    (h : W 1 2 η β = 0) :
    W (2 * j + 1) 2 (W (2 * j) 1 (power Q j) η) β = 0 := by
  refine (actualRealContinuousWedge_assoc (power Q j) η β).trans ?_
  rw [h,_root_.map_zero]

theorem vanish_transgress (Q A : Alt d 2) (η : Alt d 1) (j : ℕ) (β : Alt d 2)
    (h : W 1 2 η β = 0) :
    W (2 * j + 1) 2 (transgress Q A η j) β = 0 := by
  induction j with
  | zero => exact vanish_power Q η 0 β h
  | succ j ih =>
    rw [transgress, _root_.map_add, _root_.add_apply, vanish_power Q η (j+1) β h,add_zero]
    refine (wedge_exchange (transgress Q A η j) (Q+A) β).trans ?_
    rw [ih]
    simp

theorem transgress_sub_wedge (Q A : Alt d 2) (η : Alt d 1) (j : ℕ) (β : Alt d 2)
    (h : W 1 2 η β = 0) : transgress Q (A - β) η j = transgress Q A η j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [transgress,ih,← add_sub_assoc, _root_.map_sub,
      vanish_transgress _ _ _ _ _ h, sub_zero]

theorem flux_sub_wedge (Q A : Alt d 2) (η : Alt d 1) (ζ : E →L[ℝ] ℝ) (β : Alt d 2)
    (h : W 1 2 η β = 0) : flux Q (A - β) η ζ = flux Q A η ζ := by
  cases d with
  | zero => rfl
  | succ d => rw [flux_succ,flux_succ,transgress_sub_wedge _ _ _ _ _ h]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
