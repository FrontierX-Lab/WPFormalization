import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.PeriodicLocalL2
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderBoundaryTrace
import Papers.WP.Proof.Geometry.ActualWeakGradient.C1WeakGradient
import Papers.WP.Proof.Spectral.WeakGradientLocalL2.Closedness

/-! Completing the three original L² fields and identifying their weak derivative and traces. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem cylinder_periodic_directions (f : Plane → ℂ) (hp : cylinderPeriodic f) :
    cylinderPeriodic (cylinderDX f) ∧ cylinderPeriodic (cylinderDY f) := by
  have hc : (fun p : Plane => f (p + (0, 1))) = f := by
    funext p
    rcases p with ⟨r, θ⟩
    simpa only [Prod.mk_add_mk, add_zero] using hp r θ
  have hD (p : Plane) : fderiv ℝ f (p + (0, 1)) = fderiv ℝ f p := by
    rw [← fderiv_comp_add_right (0, 1), hc]
  refine ⟨?_, ?_⟩ <;> intro r θ
  · simpa only [Prod.mk_add_mk, add_zero, cylinderDX] using
      congrArg (fun A : Plane →L[ℝ] ℂ => A (1, 0)) (hD (r, θ))
  · simpa only [Prod.mk_add_mk, add_zero, cylinderDY] using
      congrArg (fun A : Plane →L[ℝ] ℂ => A (0, 1)) (hD (r, θ))

private theorem periodize_eq_on_cell_ae (lo hi : ℝ) (f : Plane → ℂ) :
    periodizeCylinderSmoothing f =ᵐ[cylinderMeasure lo hi] f := by
  have hM : cylinderMeasure lo hi = volume.restrict (Ioo lo hi ×ˢ Ico (0 : ℝ) 1) := by
    unfold cylinderMeasure cylinderCell
    simp only [Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ico_eq_restrict_Icc]
  rw [hM]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ico)] with p hp
  simp only [periodizeCylinderSmoothing, Int.fract_eq_self.mpr hp.2, Prod.mk.eta]

private theorem exists_periodic_cell_l2_limit (lo hi : ℝ) (v : ℕ → Plane → ℂ)
    (hL : ∀ n, MemLp (v n) 2 (cylinderMeasure lo hi))
    (hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      eLpNorm (v n - v N) 2 (cylinderMeasure lo hi) < ENNReal.ofReal ε) :
    ∃ f : Plane → ℂ, cylinderPeriodic f ∧ MemLp f 2 (cylinderMeasure lo hi) ∧
      Tendsto (fun n => eLpNorm (v n - f) 2 (cylinderMeasure lo hi)) atTop (𝓝 0) := by
  let μ := cylinderMeasure lo hi
  let u n := (hL n).toLp (v n)
  have hCau : CauchySeq u := Metric.cauchySeq_iff'.mpr (by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun n hn => edist_lt_ofReal.mp ?_⟩
    simpa only [u, Lp.edist_toLp_toLp] using hN n hn)
  obtain ⟨g, hG⟩ := cauchySeq_tendsto_of_complete hCau
  let f := periodizeCylinderSmoothing g
  have hF : f =ᵐ[μ] g := periodize_eq_on_cell_ae lo hi g
  have hf : MemLp f 2 μ := (memLp_congr_ae hF).mpr (Lp.memLp g)
  have heq : hf.toLp f = g :=
    ((MemLp.toLp_eq_toLp_iff hf (Lp.memLp g)).mpr hF).trans (Lp.toLp_coeFn g (Lp.memLp g))
  have hdist := tendsto_iff_edist_tendsto_0.mp hG
  rw [← heq] at hdist
  exact ⟨f, periodizeCylinderSmoothing_periodic g, hf,
    by simpa only [u, Lp.edist_toLp_toLp] using hdist⟩

theorem smoothCylinderSequence_complete (lo hi : ℝ) (h : lo < hi) (u : ℕ → Plane → ℂ)
    (hs : smoothCylinderSequence u) (hc : cylinderH1Cauchy lo hi u) :
    ∃ f gx gy : Plane → ℂ, ∃ leftTrace rightTrace : ℝ → ℂ,
      hasCylinderH1Traces lo hi f gx gy leftTrace rightTrace ∧
      cylinderH1Converges lo hi u f gx gy ∧ cylinderTraceConverges lo u leftTrace ∧
      cylinderTraceConverges hi u rightTrace := by
  let dx n := cylinderDX (u n)
  let dy n := cylinderDY (u n)
  let μ := cylinderMeasure lo hi
  have hUp (n : ℕ) := (hs n).2
  have hDxP (n : ℕ) := (cylinder_periodic_directions (u n) (hUp n)).1
  have hDyP (n : ℕ) := (cylinder_periodic_directions (u n) (hUp n)).2
  have hU (n : ℕ) : MemLp (u n) 2 μ := continuous_memLp_modeCell _ _ _ (hs n).1.continuous
  have hX (n : ℕ) : MemLp (dx n) 2 μ := continuous_memLp_modeCell _ _ _
    (((hs n).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hY (n : ℕ) : MemLp (dy n) 2 μ := continuous_memLp_modeCell _ _ _
    (((hs n).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨f, hfp, hf, hfc⟩ := exists_periodic_cell_l2_limit lo hi u hU (by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun n hn => (le_trans (le_add_right le_rfl) (le_add_right le_rfl)).trans_lt
      (hN n N hn le_rfl)⟩)
  obtain ⟨gx, hxp, hx, hxc⟩ := exists_periodic_cell_l2_limit lo hi dx hX (by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun n hn => (le_trans (le_add_left le_rfl) (le_add_right le_rfl)).trans_lt
      (hN n N hn le_rfl)⟩)
  obtain ⟨gy, hyp, hy, hyc⟩ := exists_periodic_cell_l2_limit lo hi dy hY (by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun n hn => (le_add_left le_rfl).trans_lt (hN n N hn le_rfl)⟩)
  have hO : IsOpen (openCylinder lo hi) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hSub {a b : Plane → ℂ} (ha : cylinderPeriodic a) (hb : cylinderPeriodic b) :
      cylinderPeriodic (a - b) := fun r θ => by simp only [Pi.sub_apply, ha r θ, hb r θ]
  have hw : WeakGradientOn (openCylinder lo hi) f gx gy := by
    apply WP.V5.Spectral.WeakL2Closed.weakGradientOn_of_local_L2_limit
      (openCylinder lo hi) hO u dx dy f gx gy
    · intro n
      exact weakGradientOn_of_C1 hO (u n) (hs n).1.contDiffOn
    · intro K hK hsub n
      exact ⟨periodic_memLp_compact_strip hK hsub (hUp n) (hU n),
        periodic_memLp_compact_strip hK hsub (hDxP n) (hX n),
        periodic_memLp_compact_strip hK hsub (hDyP n) (hY n)⟩
    · intro K hK hsub
      exact ⟨periodic_memLp_compact_strip hK hsub hfp hf,
        periodic_memLp_compact_strip hK hsub hxp hx, periodic_memLp_compact_strip hK hsub hyp hy⟩
    · intro K hK hsub
      exact ⟨tendsto_periodic_eLpNorm_compact_strip hK hsub (fun n => hSub (hUp n) hfp)
          (fun n => (hU n).sub hf) hfc,
        tendsto_periodic_eLpNorm_compact_strip hK hsub (fun n => hSub (hDxP n) hxp)
          (fun n => (hX n).sub hx) hxc,
        tendsto_periodic_eLpNorm_compact_strip hK hsub (fun n => hSub (hDyP n) hyp)
          (fun n => (hY n).sub hy) hyc⟩
  have ht : cylinderH1Converges lo hi u f gx gy := by
    simpa only [cylinderH1Converges, cylinderH1Distance, dx, dy, zero_add] using (hfc.add hxc).add hyc
  obtain ⟨l, r, hl, hr, hlt, hrt⟩ := cylinder_smooth_trace_l2 h u hs hc
  exact ⟨f, gx, gy, l, r, ⟨hw, hfp, hxp, hyp, hf, hx, hy, hl, hr, u, hs, ht, hlt, hrt⟩, ht, hlt, hrt⟩

end WP.V5.Stage1.FermiCollar
