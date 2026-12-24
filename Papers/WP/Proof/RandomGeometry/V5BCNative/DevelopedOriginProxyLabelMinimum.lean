import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourCosts
import Mathlib.Topology.Maps.Proper.Basic

/-! The genuine label-minimum time in BC Proposition 43 is chosen
measurably using the least point of the compact minimizing set. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC

private def contourMinimizingTimes (Z : C(ℝ,ℝ)) : Set I :=
  {s | ∀ t : I, Z s ≤ Z t}

private theorem isClosed_contourMinimizingTimes (Z : C(ℝ,ℝ)) :
    IsClosed (contourMinimizingTimes Z) := by
  have he : contourMinimizingTimes Z =
      ⋂ t : I, {s : I | Z s ≤ Z t} := by ext; simp [contourMinimizingTimes]
  rw [he]
  exact isClosed_iInter fun t => isClosed_le (Z.continuous.comp continuous_subtype_val) continuous_const

private theorem exists_least_contour_minimum (Z : C(ℝ,ℝ)) :
    ∃ s : I, IsLeast (contourMinimizingTimes Z) s := by
  have hF : Continuous (fun s : I => Z s) := Z.continuous.comp continuous_subtype_val
  obtain ⟨s,_,h⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set I).Nonempty)
    hF.continuousOn
  have hs : s ∈ contourMinimizingTimes Z := fun t => h (mem_univ t)
  have hC : IsCompact (contourMinimizingTimes Z) := (isClosed_contourMinimizingTimes Z).isCompact
  obtain ⟨a,ha,hmin⟩ := hC.exists_isMinOn ⟨s,hs⟩ continuous_id.continuousOn
  exact ⟨a,ha,fun _ h => hmin h⟩

/-- The first time of the global minimum on the original unit
contour. It agrees with the unique minimum time on the Brownian event. -/
def originalContourLabelFirstMinimum (Z : C(ℝ,ℝ)) : I :=
  (exists_least_contour_minimum Z).choose

theorem originalContourLabelFirstMinimum_min (Z : C(ℝ,ℝ)) :
    ∀ x ∈ Icc (0:ℝ) 1, Z (originalContourLabelFirstMinimum Z) ≤ Z x :=
  fun x hx => (exists_least_contour_minimum Z).choose_spec.1 ⟨x,hx⟩

/-- A positive label multiplier leaves the first contour minimum unchanged. -/
theorem originalContourLabelFirstMinimum_smul (Z : C(ℝ,ℝ)) (b : ℝ) (hb : 0 < b) :
    originalContourLabelFirstMinimum (b • Z) = originalContourLabelFirstMinimum Z := by
  have hTimes : contourMinimizingTimes (b • Z) = contourMinimizingTimes Z := by
    ext t
    change (∀ u : I, (b • Z) t ≤ (b • Z) u) ↔ ∀ u : I, Z t ≤ Z u
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    constructor
    · intro h u
      exact le_of_not_gt fun hu => (not_lt_of_ge (h u)) (mul_lt_mul_of_pos_left hu hb)
    · intro h u
      exact mul_le_mul_of_nonneg_left (h u) hb.le
  have hLeast : IsLeast (contourMinimizingTimes Z) (originalContourLabelFirstMinimum (b • Z)) :=
    hTimes ▸ (exists_least_contour_minimum (b • Z)).choose_spec
  exact hLeast.unique (exists_least_contour_minimum Z).choose_spec

theorem measurable_originalContourLabelFirstMinimum : Measurable originalContourLabelFirstMinimum := by
  apply measurable_of_Iic
  intro s
  let S : Set (C(ℝ,ℝ)×I) := {p | p.2 ≤ s} ∩ ⋂ t : I, {p | p.1 p.2 ≤ p.1 t}
  have hEval : Continuous (fun p : C(ℝ,ℝ)×I => p.1 p.2) := by fun_prop
  have hConst (t : I) : Continuous (fun p : C(ℝ,ℝ)×I => p.1 t) := by fun_prop
  have hS : IsClosed S :=
    (isClosed_le continuous_snd continuous_const).inter (isClosed_iInter fun t => isClosed_le hEval (hConst t))
  have he : originalContourLabelFirstMinimum ⁻¹' Iic s = Prod.fst '' S := by
    ext Z
    constructor
    · intro h
      refine ⟨(Z,originalContourLabelFirstMinimum Z),⟨h,?_⟩,rfl⟩
      exact mem_iInter.mpr fun t => (exists_least_contour_minimum Z).choose_spec.1 t
    · rintro ⟨⟨Y,t⟩,⟨ht,hY⟩,rfl⟩
      have htMin : t ∈ contourMinimizingTimes Y := fun u => mem_iInter.mp hY u
      exact ((exists_least_contour_minimum Y).choose_spec.2 htMin).trans ht
  rw [he]
  exact (isClosedMap_fst_of_compactSpace S hS).measurableSet

end WP.V5.Brownian.BC
