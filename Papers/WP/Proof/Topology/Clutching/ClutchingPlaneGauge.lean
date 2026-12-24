import Papers.WP.Proof.Topology.Clutching.ComplexDiskClamp

/-! A genuine plane gauge pair in the finite and reciprocal projective charts.
The coordinate change remains exactly z ↦ z⁻¹. -/
noncomputable section
namespace WP.CircleLift
open Set Filter Topology

def planeGaugeZero (H : C(ClosedDisk,ℂ)) : C(ℂ,ℂ) := H.comp diskClamp

theorem planeGaugeZero_fixed (H : C(ClosedDisk,ℂ)) (z : ClosedDisk) :
    planeGaugeZero H z = H z := by
  change H (diskClamp z) = H z
  rw [diskClamp_fixed]

theorem planeGaugeZero_nonzero (H : C(ClosedDisk,ℂ)) (hH : ∀ z,H z ≠ 0) (z : ℂ) :
    planeGaugeZero H z ≠ 0 := hH _

theorem planeGaugeZero_exterior (h : C(Circle,ℂ)) (H : C(ClosedDisk,ℂ))
    (hb : ∀ z,H (boundaryPoint z) = h z) (z : ℂ) (hz : z ≠ 0) (hn : 1 ≤ ‖z‖) :
    planeGaugeZero H z = h (phase z hz) := by
  change H (diskClamp z) = _
  rw [diskClamp_exterior z hz hn,hb]

def planeGaugeInfinityFun (h : C(Circle,ℂ)) (H : C(ClosedDisk,ℂ)) (w : ℂ) : ℂ :=
  if w = 0 then 1 else planeGaugeZero H w⁻¹ / h (planePhase w⁻¹)

@[simp] theorem planeGaugeInfinityFun_zero (h : C(Circle,ℂ)) (H : C(ClosedDisk,ℂ)) :
    planeGaugeInfinityFun h H 0 = 1 := by simp [planeGaugeInfinityFun]

theorem planeGaugeInfinityFun_nonzero_formula (h : C(Circle,ℂ)) (H : C(ClosedDisk,ℂ))
    (w : ℂ) (hw : w ≠ 0) :
    planeGaugeInfinityFun h H w = planeGaugeZero H w⁻¹ / h (phase w⁻¹ (inv_ne_zero hw)) := by
  rw [planeGaugeInfinityFun,ite_eq_right hw,planePhase_of_ne_zero _ (inv_ne_zero hw)]

/-- The actual reciprocal-chart gauge is identically one on the entire unit disk. -/
theorem planeGaugeInfinityFun_small (h : C(Circle,ℂ)) (hh : ∀ z,h z ≠ 0)
    (H : C(ClosedDisk,ℂ)) (hb : ∀ z,H (boundaryPoint z) = h z)
    (w : ℂ) (hw : ‖w‖ ≤ 1) : planeGaugeInfinityFun h H w = 1 := by
  by_cases hw0 : w = 0
  · subst w
    exact planeGaugeInfinityFun_zero h H
  have hinv : 1 ≤ ‖w⁻¹‖ := by
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).2 hw
  rw [planeGaugeInfinityFun_nonzero_formula h H w hw0,
    planeGaugeZero_exterior h H hb w⁻¹ (inv_ne_zero hw0) hinv,div_self (hh _)]

theorem planeGaugeInfinityFun_continuous (h : C(Circle,ℂ)) (hh : ∀ z,h z ≠ 0)
    (H : C(ClosedDisk,ℂ)) (hb : ∀ z,H (boundaryPoint z) = h z) :
    Continuous (planeGaugeInfinityFun h H) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases hw : w = 0
  · subst w
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds (by simp : ‖(0 : ℂ)‖ < 1)]
      with z hz
    exact planeGaugeInfinityFun_small h hh H hb z hz.le
  · have hinv : ContinuousAt (fun z : ℂ => z⁻¹) w := continuousAt_inv₀ hw
    have hphase := (planePhase_continuousAt w⁻¹ (inv_ne_zero hw)).comp hinv
    have hc := ((planeGaugeZero H).continuous.continuousAt.comp hinv).div
      (h.continuous.continuousAt.comp hphase) (hh _)
    apply hc.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    exact ite_eq_right hz

def planeGaugeInfinity (h : C(Circle,ℂ)) (hh : ∀ z,h z ≠ 0)
    (H : C(ClosedDisk,ℂ)) (hb : ∀ z,H (boundaryPoint z) = h z) : C(ℂ,ℂ) :=
  ⟨planeGaugeInfinityFun h H,planeGaugeInfinityFun_continuous h hh H hb⟩

theorem planeGaugeInfinity_nonzero (h : C(Circle,ℂ)) (hh : ∀ z,h z ≠ 0)
    (H : C(ClosedDisk,ℂ)) (hH : ∀ z,H z ≠ 0) (hb : ∀ z,H (boundaryPoint z) = h z)
    (w : ℂ) : planeGaugeInfinity h hh H hb w ≠ 0 := by
  by_cases hw : w = 0
  · subst w
    change planeGaugeInfinityFun h H 0 ≠ 0
    rw [planeGaugeInfinityFun_zero]
    exact one_ne_zero
  · change planeGaugeInfinityFun h H w ≠ 0
    rw [planeGaugeInfinityFun_nonzero_formula h H w hw]
    exact div_ne_zero (planeGaugeZero_nonzero H hH _) (hh _)

theorem planeGauge_pair_overlap (h : C(Circle,ℂ)) (hh : ∀ z,h z ≠ 0)
    (H : C(ClosedDisk,ℂ)) (hH : ∀ z,H z ≠ 0) (hb : ∀ z,H (boundaryPoint z) = h z)
    (z : ℂ) (hz : z ≠ 0) :
    planeGaugeZero H z / planeGaugeInfinity h hh H hb z⁻¹ = h (phase z hz) := by
  change planeGaugeZero H z / planeGaugeInfinityFun h H z⁻¹ = _
  rw [planeGaugeInfinityFun,ite_eq_right (inv_ne_zero hz),inv_inv,planePhase_of_ne_zero z hz]
  have hu := planeGaugeZero_nonzero H hH z
  field_simp [hu]

/-- Exact gauge-pair existence in the actual finite/reciprocal plane coordinates. -/
theorem exists_plane_gauge_pair (h : C(Circle,ℂ)) (hh : ∀ z,h z ≠ 0)
    (hw : winding (normalizedLoop (phaseMap h hh)) = 0) :
    ∃ u₀ u₁ : C(ℂ,ℂ), (∀ z,u₀ z ≠ 0) ∧ (∀ w,u₁ w ≠ 0) ∧
      (∀ (z : ℂ) (hz : z ≠ 0),u₀ z / u₁ z⁻¹ = h (phase z hz)) ∧
      (∀ w : ℂ,‖w‖ ≤ 1 → u₁ w = 1) := by
  obtain ⟨H,hH,hb⟩ := exists_nonzero_complex_disk_extension h hh hw
  refine ⟨planeGaugeZero H,planeGaugeInfinity h hh H hb,
    planeGaugeZero_nonzero H hH,planeGaugeInfinity_nonzero h hh H hH hb,?_,?_⟩
  · exact planeGauge_pair_overlap h hh H hH hb
  · exact planeGaugeInfinityFun_small h hh H hb

end WP.CircleLift
