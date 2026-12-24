import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.ActualSimpleFullCollarMass
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderH1TraceBound

/-! A trace furnished by the original H1 approximation is the actual C1
boundary value when the functions agree in the open cylinder. This is a
proved uniqueness result, not a new boundary-value assumption. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem unit_cylinder_H1_traces_eq_C1 (a : ℝ) (f gx gy v : Plane → ℂ)
    (qL qR : ℝ → ℂ) (ht : hasCylinderH1Traces a (a + 1) f gx gy qL qR)
    (hv : ContDiff ℝ 1 v) (hfv : EqOn f v (openCylinder a (a + 1))) :
    (qL =ᵐ[circleMeasure] fun theta => v (a, theta)) ∧
      (qR =ᵐ[circleMeasure] fun theta => v (a + 1, theta)) := by
  have hopen : IsOpen (openCylinder a (a + 1)) :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)
  have hwv := weakGradientOn_of_C1 hopen v hv.contDiffOn
  have hfw := weakGradientOn_congr_function hopen.measurableSet hfv ht.1
  obtain ⟨hx, _hy⟩ := weakGradientOn_unique hopen hfw hwv
  have hsub : cylinderCell a (a + 1) ⊆ openCylinder a (a + 1) := fun _ hp => hp.1
  have hxa : gx =ᵐ[cylinderMeasure a (a + 1)] cylinderDX v :=
    ae_restrict_of_ae_restrict_of_subset hsub hx
  have hfa : f =ᵐ[cylinderMeasure a (a + 1)] v := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
    exact hfv (hsub hp)
  rcases ht with ⟨_hw, _hp, _hpx, _hpy, _hf, _hx, _hy, hqL, hqR, seq, hs, hc, hL, hR⟩
  have h0 : Tendsto (fun n => eLpNorm (seq n - f) 2 (cylinderMeasure a (a + 1)))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall fun _ => le_trans (le_add_right le_rfl) (le_add_right le_rfl)
  have h1 : Tendsto (fun n => eLpNorm (cylinderDX (seq n) - gx) 2
      (cylinderMeasure a (a + 1))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall fun _ => le_trans (le_add_left le_rfl) (le_add_right le_rfl)
  have h0v : Tendsto (fun n => eLpNorm (seq n - v) 2 (cylinderMeasure a (a + 1)))
      atTop (𝓝 0) := by
    convert h0 using 1
    ext n
    apply eLpNorm_congr_ae
    filter_upwards [hfa] with p hp
    simp only [Pi.sub_apply, hp]
  have h1v : Tendsto (fun n => eLpNorm (cylinderDX (seq n) - cylinderDX v) 2
      (cylinderMeasure a (a + 1))) atTop (𝓝 0) := by
    convert h1 using 1
    ext n
    apply eLpNorm_congr_ae
    filter_upwards [hxa] with p hp
    simp only [Pi.sub_apply, hp]
  have hdX (n : ℕ) : cylinderDX (seq n - v) = cylinderDX (seq n) - cylinderDX v := by
    funext p
    unfold cylinderDX
    rw [fderiv_sub ((hs n).1.differentiable (by norm_num) p)
      (hv.differentiable (by norm_num) p), sub_apply]
    rfl
  have hm (n : ℕ) : MemLp (seq n - v) 2 (cylinderMeasure a (a + 1)) :=
    continuous_memLp_modeCell a (a + 1) _ (((hs n).1.continuous).sub hv.continuous)
  have hmx (n : ℕ) : MemLp (cylinderDX (seq n) - cylinderDX v) 2
      (cylinderMeasure a (a + 1)) :=
    continuous_memLp_modeCell a (a + 1) _
      ((((hs n).1.continuous_fderiv (by norm_num)).clm_apply continuous_const).sub
        ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const))
  have t0 : Tendsto (fun n => lpNorm (seq n - v) 2 (cylinderMeasure a (a + 1)))
      atTop (𝓝 0) := by
    simpa only [sub_zero, lpNorm_zero] using L2_lpNorm_tendsto_of_eLpNorm_sub
      _ (fun n => seq n - v) 0 hm MemLp.zero (by simpa only [sub_zero] using h0v)
  have t1 : Tendsto (fun n => lpNorm (cylinderDX (seq n) - cylinderDX v) 2
      (cylinderMeasure a (a + 1))) atTop (𝓝 0) := by
    simpa only [sub_zero, lpNorm_zero] using L2_lpNorm_tendsto_of_eLpNorm_sub
      _ (fun n => cylinderDX (seq n) - cylinderDX v) 0 hmx MemLp.zero
        (by simpa only [sub_zero] using h1v)
  have endpoint (x : ℝ) (q : ℝ → ℂ) (hq : MemLp q 2 circleMeasure)
      (htq : cylinderTraceConverges x seq q)
      (hbound : ∀ n, (∫ theta, ‖(seq n - v) (x, theta)‖ ^ 2 ∂circleMeasure) ≤
        2 * ((∫ p, ‖cylinderDX (seq n - v) p‖ ^ 2 ∂cylinderMeasure a (a + 1)) +
          ∫ p, ‖(seq n - v) p‖ ^ 2 ∂cylinderMeasure a (a + 1))) :
      q =ᵐ[circleMeasure] fun theta => v (x, theta) := by
    have hvx : MemLp (fun theta => v (x, theta)) 2 circleMeasure :=
      continuous_circle_memLp _ (hv.continuous.comp (continuous_const.prodMk continuous_id))
    have hsq := hq.sub hvx
    have hsn (n : ℕ) := continuous_circle_memLp (fun theta => (seq n - v) (x, theta))
      ((((hs n).1.continuous).sub hv.continuous).comp (continuous_const.prodMk continuous_id))
    have ht' : Tendsto (fun n => eLpNorm ((fun theta => (seq n - v) (x, theta)) -
        (q - fun theta => v (x, theta))) 2 circleMeasure) atTop (𝓝 0) := by
      unfold cylinderTraceConverges at htq
      convert htq using 1
      ext n
      congr 1
      funext theta
      simp only [Pi.sub_apply]
      ring
    have t := L2_lpNorm_tendsto_of_eLpNorm_sub _ _ _ hsn hsq ht'
    have tz : lpNorm (q - fun theta => v (x, theta)) 2 circleMeasure ^ 2 ≤ 0 := by
      apply le_of_tendsto_of_tendsto (t.pow 2)
        (show Tendsto (fun n => 2 *
          (lpNorm (cylinderDX (seq n) - cylinderDX v) 2 (cylinderMeasure a (a + 1)) ^ 2 +
            lpNorm (seq n - v) 2 (cylinderMeasure a (a + 1)) ^ 2)) atTop (𝓝 0) by
          simpa using ((t1.pow 2).add (t0.pow 2)).const_mul 2)
      apply Eventually.of_forall
      intro n
      simpa only [L2_lpNorm_square_integral _ _ (hsn n),
        L2_lpNorm_square_integral _ _ (hm n), hdX,
        L2_lpNorm_square_integral _ _ (hmx n)] using hbound n
    have hz : lpNorm (q - fun theta => v (x, theta)) 2 circleMeasure = 0 := by nlinarith
    have heq := (lpNorm_eq_zero hsq (by norm_num)).mp hz
    filter_upwards [heq] with theta htheta
    exact sub_eq_zero.mp htheta
  have hb (n : ℕ) := C1_cylinder_boundary_trace_bound a (seq n - v) ((hs n).1.sub hv)
  exact ⟨endpoint a qL hqL hL (fun n => (hb n).1),
    endpoint (a + 1) qR hqR hR (fun n => (hb n).2)⟩

end WP.V5.Stage1.FermiCollar
