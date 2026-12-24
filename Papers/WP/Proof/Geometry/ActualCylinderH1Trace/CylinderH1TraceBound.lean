import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderC1TraceBound
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.ApprovedCylinderH1Density

/-! The OWN trace bound survives the SAME genuine smooth H1 approximation.
The only new ordinary input supplies approximation and traces, not bounds. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem L2_lpNorm_square_integral {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (f : X → ℂ) (hf : MemLp f 2 mu) :
    lpNorm f 2 mu ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂mu := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)

theorem L2_lpNorm_tendsto_of_eLpNorm_sub {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (seq : ℕ → X → ℂ) (f : X → ℂ)
    (hs : ∀ n, MemLp (seq n) 2 mu) (hf : MemLp f 2 mu)
    (hc : Tendsto (fun n => eLpNorm (seq n - f) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (seq n) 2 mu) atTop (𝓝 (lpNorm f 2 mu)) := by
  have ht : Tendsto (fun n => (hs n).toLp (seq n)) atTop (𝓝 (hf.toLp f)) :=
    tendsto_iff_edist_tendsto_0.mpr (by simpa only [Lp.edist_toLp_toLp] using hc)
  simpa only [Function.comp_def, Lp.norm_toLp, toReal_eLpNorm] using
    (continuous_norm.tendsto (hf.toLp f)).comp ht

theorem continuous_circle_memLp (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f 2 circleMeasure := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc

theorem unit_cylinder_H1_boundary_bound (a : ℝ) (f gx gy : Plane → ℂ)
    (qL qR : ℝ → ℂ) (ht : hasCylinderH1Traces a (a + 1) f gx gy qL qR) :
    (∫ theta, ‖qL theta‖ ^ 2 ∂circleMeasure) ≤
      2 * ((∫ p, ‖gx p‖ ^ 2 ∂cylinderMeasure a (a + 1)) +
        ∫ p, ‖f p‖ ^ 2 ∂cylinderMeasure a (a + 1)) ∧
    (∫ theta, ‖qR theta‖ ^ 2 ∂circleMeasure) ≤
      2 * ((∫ p, ‖gx p‖ ^ 2 ∂cylinderMeasure a (a + 1)) +
        ∫ p, ‖f p‖ ^ 2 ∂cylinderMeasure a (a + 1)) := by
  rcases ht with ⟨_hw, _hp, _hpx, _hpy, hf, hx, _hy, hqL, hqR, seq, hs, hc, hL, hR⟩
  have h0 : Tendsto (fun n => eLpNorm (seq n - f) 2 (cylinderMeasure a (a + 1)))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall fun _ =>
        le_trans (le_add_right le_rfl) (le_add_right le_rfl)
  have h1 : Tendsto (fun n => eLpNorm (cylinderDX (seq n) - gx) 2
      (cylinderMeasure a (a + 1))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall fun _ =>
        le_trans (le_add_left le_rfl) (le_add_right le_rfl)
  have hm (n : ℕ) : MemLp (seq n) 2 (cylinderMeasure a (a + 1)) :=
    continuous_memLp_modeCell a (a + 1) _ (hs n).1.continuous
  have hmx (n : ℕ) : MemLp (cylinderDX (seq n)) 2 (cylinderMeasure a (a + 1)) :=
    continuous_memLp_modeCell a (a + 1) _
      (((hs n).1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hmt (n : ℕ) (x : ℝ) : MemLp (fun theta => seq n (x, theta)) 2 circleMeasure :=
    continuous_circle_memLp _ ((hs n).1.continuous.comp
      (continuous_const.prodMk continuous_id))
  have t0 := L2_lpNorm_tendsto_of_eLpNorm_sub _ seq f hm hf h0
  have t1 := L2_lpNorm_tendsto_of_eLpNorm_sub _ (fun n => cylinderDX (seq n)) gx hmx hx h1
  have tL := L2_lpNorm_tendsto_of_eLpNorm_sub _ (fun n theta => seq n (a, theta)) qL
    (fun n => hmt n a) hqL hL
  have tR := L2_lpNorm_tendsto_of_eLpNorm_sub _ (fun n theta => seq n (a + 1, theta)) qR
    (fun n => hmt n (a + 1)) hqR hR
  have tb := ((t1.pow 2).add (t0.pow 2)).const_mul 2
  have hb (n : ℕ) := C1_cylinder_boundary_trace_bound a (seq n) (hs n).1
  have hleft : lpNorm qL 2 circleMeasure ^ 2 ≤
      2 * (lpNorm gx 2 (cylinderMeasure a (a + 1)) ^ 2 +
        lpNorm f 2 (cylinderMeasure a (a + 1)) ^ 2) := by
    apply le_of_tendsto_of_tendsto (tL.pow 2) tb
    apply Eventually.of_forall
    intro n
    simpa only [L2_lpNorm_square_integral _ _ (hmt n a),
      L2_lpNorm_square_integral _ _ (hmx n), L2_lpNorm_square_integral _ _ (hm n)] using (hb n).1
  have hright : lpNorm qR 2 circleMeasure ^ 2 ≤
      2 * (lpNorm gx 2 (cylinderMeasure a (a + 1)) ^ 2 +
        lpNorm f 2 (cylinderMeasure a (a + 1)) ^ 2) := by
    apply le_of_tendsto_of_tendsto (tR.pow 2) tb
    apply Eventually.of_forall
    intro n
    simpa only [L2_lpNorm_square_integral _ _ (hmt n (a + 1)),
      L2_lpNorm_square_integral _ _ (hmx n), L2_lpNorm_square_integral _ _ (hm n)] using (hb n).2
  constructor
  · simpa only [L2_lpNorm_square_integral _ _ hqL, L2_lpNorm_square_integral _ _ hx,
      L2_lpNorm_square_integral _ _ hf] using hleft
  · simpa only [L2_lpNorm_square_integral _ _ hqR, L2_lpNorm_square_integral _ _ hx,
      L2_lpNorm_square_integral _ _ hf] using hright

theorem actual_periodic_weak_H1_unit_traces (a : ℝ) (f gx gy : Plane → ℂ)
    (hw : WeakGradientOn (openCylinder a (a + 1)) f gx gy)
    (hp : cylinderPeriodic f) (hpx : cylinderPeriodic gx) (hpy : cylinderPeriodic gy)
    (hf : MemLp f 2 (cylinderMeasure a (a + 1)))
    (hx : MemLp gx 2 (cylinderMeasure a (a + 1)))
    (hy : MemLp gy 2 (cylinderMeasure a (a + 1))) :
    ∃ qL qR : ℝ → ℂ, hasCylinderH1Traces a (a + 1) f gx gy qL qR ∧
      (∫ theta, ‖qL theta‖ ^ 2 ∂circleMeasure) ≤
        2 * ((∫ p, ‖gx p‖ ^ 2 ∂cylinderMeasure a (a + 1)) +
          ∫ p, ‖f p‖ ^ 2 ∂cylinderMeasure a (a + 1)) ∧
      (∫ theta, ‖qR theta‖ ^ 2 ∂circleMeasure) ≤
        2 * ((∫ p, ‖gx p‖ ^ 2 ∂cylinderMeasure a (a + 1)) +
          ∫ p, ‖f p‖ ^ 2 ∂cylinderMeasure a (a + 1)) := by
  obtain ⟨qL, qR, ht⟩ := ApprovedClassical.cylinder_h1_density a (a + 1) (by linarith)
    f gx gy hw hp hpx hpy hf hx hy
  exact ⟨qL, qR, ht, unit_cylinder_H1_boundary_bound a f gx gy qL qR ht⟩

end WP.V5.Stage1.FermiCollar
