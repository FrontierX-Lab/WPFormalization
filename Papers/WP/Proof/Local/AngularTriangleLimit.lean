import Papers.WP.Proof.Local.AngularMajorantIntegral

/-! Two applications of dominated convergence on the open angular triangle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure


theorem angular_interval_limit {a : ℝ} (ha : 0 ≤ a) {u : ℝ → ℝ → ℝ} {v b : ℝ → ℝ}
    (hu : ∀ e, 0 < e → Continuous (u e)) (hb : IntervalIntegrable b volume 0 a)
    (hm : ∀ e, 0 < e → ∀ x ∈ Ioo 0 a, |u e x| ≤ b x)
    (hv : ∀ x ∈ Ioo 0 a, Tendsto (fun e => u e x) (𝓝[>] 0) (𝓝 (v x))) :
    Tendsto (fun e => ∫ x in 0..a, u e x) (𝓝[>] 0) (𝓝 (∫ x in 0..a, v x)) ∧
    ∀ e, 0 < e → |∫ x in 0..a, u e x| ≤ ∫ x in 0..a, b x := by
  have hi : Integrable b (volume.restrict (Ioo 0 a)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hb).mono_set Ioo_subset_Ioc_self
  have hme (e : ℝ) (he : 0 < e) :
      ∀ᵐ x ∂volume.restrict (Ioo 0 a), ‖u e x‖ ≤ b x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (Real.norm_eq_abs _).trans_le (hm e he x hx)
  simp only [intervalIntegral.integral_of_le ha, ← restrict_Ioo_eq_restrict_Ioc]
  constructor
  · exact tendsto_integral_filter_of_dominated_convergence b
      (eventually_mem_nhdsWithin.mono fun e he => (hu e he).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun e he => hme e he) hi
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => hv x hx)
  · intro e he
    exact (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le hi (hme e he))

theorem continuous_weightedCyclic {e : ℝ} (he : 0 < e) :
    Continuous (fun z : ℝ × ℝ => weightedCyclic e z.1 z.2) := by
  have hc := continuous_actualRegularizedCotangent he
  have hH := actual_H_continuous
  unfold weightedCyclic angularTripleWeight cyclicCotangent
  fun_prop

theorem weightedCyclic_slice {x B : ℝ} (hx : x ∈ Ioo 0 Real.pi)
    (hB : ∀ e, 0 < e → ∀ y, 0 < y → x + y < Real.pi →
      |weightedCyclic e x y| ≤ angleMajorant B x y) :
    Tendsto (fun e => ∫ y in 0..Real.pi-x, weightedCyclic e x y) (𝓝[>] 0)
      (𝓝 (∫ y in 0..Real.pi-x, angularTripleWeight x y)) ∧
    ∀ e, 0 < e → |∫ y in 0..Real.pi-x, weightedCyclic e x y| ≤ angularOuterBound B x := by
  have hu (e : ℝ) (he : 0 < e) : Continuous (weightedCyclic e x) := by
    have hc := continuous_actualRegularizedCotangent he
    have hH := actual_H_continuous
    unfold weightedCyclic angularTripleWeight cyclicCotangent
    fun_prop
  obtain ⟨hi,hv⟩ := angleMajorant_slice B hx.1 hx.2
  rw [← hv]
  refine angular_interval_limit (a := Real.pi-x) (u := fun e => weightedCyclic e x)
    (v := angularTripleWeight x) (b := angleMajorant B x) (sub_nonneg.mpr hx.2.le) hu hi ?_ ?_
  · intro e he y hy
    exact hB e he y hy.1 (by linarith [hy.2])
  · intro y hy
    exact weightedCyclic_limit hx.1 hy.1 (by linarith [hy.2])

theorem triangleMass_limit :
    Tendsto (fun e => triangleMass (weightedCyclic e)) (𝓝[>] 0)
      (𝓝 (triangleMass angularTripleWeight)) := by
  obtain ⟨B, _, hB⟩ := weightedCyclic_bound
  have hs (x : ℝ) (hx : x ∈ Ioo 0 Real.pi) :=
    weightedCyclic_slice (B := B) hx (fun e he y hy => hB e he x y hx.1 hy)
  have hu (e : ℝ) (he : 0 < e) :
      Continuous (fun x => ∫ y in 0..Real.pi-x, weightedCyclic e x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (continuous_weightedCyclic he) (continuous_const.sub continuous_id)
  unfold triangleMass
  exact (angular_interval_limit (a := Real.pi) (b := angularOuterBound B)
    (u := fun e x => ∫ y in 0..Real.pi-x, weightedCyclic e x y)
    (v := fun x => ∫ y in 0..Real.pi-x, angularTripleWeight x y)
    Real.pi_pos.le hu (angularOuterBound_integrable B)
    (fun e he x hx => (hs x hx).2 e he) (fun x hx => (hs x hx).1)).1

end WP.V5.Brownian.StationaryAnalytic
