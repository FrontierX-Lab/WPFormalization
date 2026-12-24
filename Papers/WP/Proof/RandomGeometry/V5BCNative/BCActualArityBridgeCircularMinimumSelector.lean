import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeUniqueCircularMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyLabelMinimum
import Mathlib.Analysis.Normed.Group.AddCircle

/-! A measurable circular argmin and continuous minimum gap for the genuine arity paths. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set WP.Probability.Wiener
open scoped NNReal unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)
private abbrev Circle := AddCircle (1 : ℝ)
private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def realExtension (x : ArityPath) : C(ℝ, ℝ) :=
  ⟨fun t => actualArityBridgePeriodic x (t : Circle),
    (actualArityBridgePeriodic x).continuous.comp (AddCircle.continuous_mk' 1)⟩

private theorem measurable_realExtension : Measurable realExtension := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval (t : Circle)).comp
    continuous_actualArityBridgePeriodic.measurable

/-- Measurably choose the earliest original unit-time point giving the circular minimum. -/
def actualArityBridgeCircularMinimum (x : ArityPath) : Circle :=
  ((originalContourLabelFirstMinimum (realExtension x) : ℝ) : Circle)

theorem measurable_actualArityBridgeCircularMinimum : Measurable actualArityBridgeCircularMinimum :=
  ((AddCircle.continuous_mk' 1).measurable.comp measurable_subtype_coe).comp
    (measurable_originalContourLabelFirstMinimum.comp measurable_realExtension)

theorem actualArityBridgeCircularMinimum_minimizes (x : ArityPath) (v : Circle) :
    actualArityBridgePeriodic x (actualArityBridgeCircularMinimum x) ≤
      actualArityBridgePeriodic x v := by
  let t := AddCircle.equivIco (1 : ℝ) 0 v
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨t.2.1, by simpa only [zero_add] using t.2.2.le⟩
  have h := originalContourLabelFirstMinimum_min (realExtension x) t ht
  change actualArityBridgePeriodic x (actualArityBridgeCircularMinimum x) ≤
    actualArityBridgePeriodic x ((t : ℝ) : Circle) at h
  rwa [show ((t : ℝ) : Circle) = v from AddCircle.coe_equivIco] at h

/-- The vertical excess above the circular minimum read at the original cyclic point. -/
def actualArityBridgeCircularGap (p : ArityPath × Circle) : ℝ :=
  actualArityBridgePeriodic p.1 p.2 - actualArityBridgeMinimum (actualArityBridgePeriodic p.1)

theorem continuous_actualArityBridgeCircularGap : Continuous actualArityBridgeCircularGap := by
  have F : Continuous (fun p : ArityPath × Circle => actualArityBridgePeriodic p.1) :=
    continuous_actualArityBridgePeriodic.comp continuous_fst
  exact (continuous_eval.comp (F.prodMk continuous_snd)).sub
    (continuous_actualArityBridgeMinimum.comp F)

theorem actualArityBridgeCircularGap_nonneg (x : ArityPath) (u : Circle) :
    0 ≤ actualArityBridgeCircularGap (x, u) :=
  sub_nonneg.2 (actualArityBridgeMinimum_le _ _)

theorem actualArityBridgeCircularGap_eq_zero_iff (x : ArityPath) (u : Circle) :
    actualArityBridgeCircularGap (x, u) = 0 ↔ ∀ v : Circle,
      actualArityBridgePeriodic x u ≤ actualArityBridgePeriodic x v := by
  unfold actualArityBridgeCircularGap
  rw [sub_eq_zero]
  constructor
  · intro h v
    rw [h]
    exact actualArityBridgeMinimum_le _ _
  · intro h
    apply le_antisymm _ (actualArityBridgeMinimum_le _ _)
    obtain ⟨v, hv⟩ : ∃ v : Circle, actualArityBridgeMinimum (actualArityBridgePeriodic x) =
        actualArityBridgePeriodic x v := by unfold actualArityBridgeMinimum; exact ⟨_, rfl⟩
    rw [hv]
    exact h v

/-- A path has at most one true minimum on the time circle. -/
def actualArityBridgeUniqueArgmin (x : ArityPath) : Prop :=
  ∀ u v : Circle, actualArityBridgeCircularGap (x, u) = 0 →
    actualArityBridgeCircularGap (x, v) = 0 → u = v

theorem measurableSet_actualArityBridgeUniqueArgmin :
    MeasurableSet {x | actualArityBridgeUniqueArgmin x} := by
  let E (n : ℕ) : Set (ArityPath × (Circle × Circle)) :=
    {p | actualArityBridgeCircularGap (p.1, p.2.1) = 0} ∩
      {p | actualArityBridgeCircularGap (p.1, p.2.2) = 0} ∩
      {p | ((n : ℝ) + 1)⁻¹ ≤ dist p.2.1 p.2.2}
  have hClosed (n : ℕ) : IsClosed (E n) := by
    have hU : Continuous (fun p : ArityPath × (Circle × Circle) => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hV : Continuous (fun p : ArityPath × (Circle × Circle) => p.2.2) :=
      continuous_snd.comp continuous_snd
    have hL := continuous_actualArityBridgeCircularGap.comp (continuous_fst.prodMk hU)
    have hR := continuous_actualArityBridgeCircularGap.comp (continuous_fst.prodMk hV)
    exact ((isClosed_eq hL continuous_const).inter (isClosed_eq hR continuous_const)).inter
      (isClosed_le continuous_const (hU.dist hV))
  have hE : {x | actualArityBridgeUniqueArgmin x}ᶜ = ⋃ n, Prod.fst '' E n := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      unfold actualArityBridgeUniqueArgmin at h
      push Not at h
      obtain ⟨u, v, hU, hV, hNe⟩ := h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hNe)
      refine ⟨n, (x, u, v), ⟨⟨hU, hV⟩, ?_⟩, rfl⟩
      change ((n : ℝ) + 1)⁻¹ ≤ dist u v
      simpa only [one_div] using hn.le
    · rintro ⟨n, ⟨x', u, v⟩, ⟨⟨hu, hv⟩, hD⟩, rfl⟩ h
      have hEq := h u v hu hv
      change ((n : ℝ) + 1)⁻¹ ≤ dist u v at hD
      rw [hEq, dist_self] at hD
      exact (not_le_of_gt (inv_pos.2 (by positivity))) hD
  exact (hE.symm ▸ MeasurableSet.iUnion
    (fun n => (isClosedMap_fst_of_compactSpace _ (hClosed n)).measurableSet)).of_compl

/-- The actual centered Wiener law is supported on paths with one circular argmin. -/
theorem actualMarkedBridgeWienerLaw_ae_uniqueArgmin :
    ∀ᵐ X ∂(actualMarkedBridgeWienerLaw 0 : Measure ArityPath), actualArityBridgeUniqueArgmin X := by
  change ∀ᵐ X ∂standardWienerPathLaw.toMeasure.map (actualMarkedBridgeWiener 0),
    actualArityBridgeUniqueArgmin X
  rw [ae_map_iff (measurable_actualMarkedBridgeWiener 0).aemeasurable
    measurableSet_actualArityBridgeUniqueArgmin]
  filter_upwards [actualCenteredArityBridge_ae_unique_circular_minimum] with B hB
  have hEq : actualMarkedBridgeWiener 0 B = actualMarkedBridgeCenteredWiener B := by
    ext t
    change actualMarkedBridgeCenteredWiener B t + (t : ℝ) * 0 = _
    simp
  rw [hEq]
  intro u v hu hv
  obtain ⟨w, _, hW⟩ := hB
  exact (hW u ((actualArityBridgeCircularGap_eq_zero_iff _ _).1 hu)).trans
    (hW v ((actualArityBridgeCircularGap_eq_zero_iff _ _).1 hv)).symm

end WP.V5.Brownian.BC.OrdinaryOffspring
