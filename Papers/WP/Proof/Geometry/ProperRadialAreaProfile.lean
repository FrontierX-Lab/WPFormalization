import Papers.WP.Proof.Geometry.ActualHyperbolicRadialArea
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! Continuous full-area profiles, including locally finite infinite area. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.MeasuredGeometry

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology UpperHalfPlane MatrixGroups

/-- Zero sphere mass gives continuity of the original restricted ball mass.
Only compact balls need finite measure. -/
theorem continuous_closedBall_mass_of_sphere_zero {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (o : X) (hSphere : ∀ r : ℝ, μ (sphere o r) = 0) :
    Continuous (fun r : ℝ => μ (closedBall o r)) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply continuousAt_iff_continuous_left'_right'.mpr
  constructor
  · let s := fun n : ℕ => r-1/((n:ℝ)+1)
    have hslt (n : ℕ) : s n < r := sub_lt_self _ (by positivity)
    have hs : Tendsto s atTop (𝓝 r) := by
      have hc : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
      have h := hc.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [sub_zero] using h
    have hsMono : Monotone s := by
      intro i j hij
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)) _
    have hUnion : (⋃ n, closedBall o (s n)) = ball o r := by
      apply Set.Subset.antisymm
      · exact iUnion_subset (fun n => closedBall_subset_ball (hslt n))
      · intro x hx
        have hx' : dist x o < r := hx
        obtain ⟨n,hn⟩ := (hs.eventually (eventually_gt_nhds hx')).exists
        exact mem_iUnion.mpr ⟨n,hn.le⟩
    have hMass : μ (ball o r) = μ (closedBall o r) := by
      rw [←closedBall_sdiff_sphere,measure_sdiff_null (hSphere r)]
    have hSeq := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n => closedBall o (s n))
      (fun _ _ hij => closedBall_subset_closedBall (hsMono hij))
    rw [hUnion,hMass] at hSeq
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨n,hn⟩ := (hSeq.eventually (eventually_gt_nhds hb)).exists
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hslt n))] with t ht
      exact hn.trans_le (measure_mono (closedBall_subset_closedBall ht.le))
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (measure_mono (closedBall_subset_closedBall ht.le)).trans_lt hb
  · have h := tendsto_measure_biInter_gt (μ := μ) (s := fun t : ℝ => closedBall o t) (a := r)
      (fun _ _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
      (fun _ _ _ h => closedBall_subset_closedBall h)
      ⟨r+1,by linarith,(isCompact_closedBall o (r+1)).measure_lt_top.ne⟩
    change Tendsto (fun t : ℝ => μ (closedBall o t)) (𝓝[>] r) (𝓝 (μ (closedBall o r)))
    simpa only [Metric.biInter_gt_closedBall,Function.comp_def] using h

theorem continuous_real_closedBall_mass_of_sphere_zero {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (o : X) (hSphere : ∀ r : ℝ, μ (sphere o r) = 0) :
    Continuous (fun r : ℝ => (μ (closedBall o r)).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hFin : μ (closedBall o r) ≠ ⊤ := (isCompact_closedBall o r).measure_lt_top.ne
  have hAt : Tendsto (fun x : ℝ => μ (closedBall o x)) (𝓝 r) (𝓝 (μ (closedBall o r))) :=
    (continuous_closedBall_mass_of_sphere_zero μ o hSphere).continuousAt
  exact (ENNReal.continuousAt_toReal hFin).tendsto.comp hAt

/-- The full area is also continuous when both the original root and the
radius move. No smooth choice of coordinates on moduli is used. -/
theorem continuous_closedBall_mass_joint_of_sphere_zero {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (hSphere : ∀ o : X, ∀ r : ℝ, μ (sphere o r) = 0) :
    Continuous (fun x : X × ℝ => μ (closedBall x.1 x.2)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨o,r⟩
  let e : X × ℝ → ℝ := fun x => dist x.1 o + |x.2-r|
  have he : Continuous e :=
    (continuous_fst.dist continuous_const).add ((continuous_snd.sub continuous_const).abs)
  have hZero : e (o,r) = 0 := by simp [e]
  have h0 : Tendsto e (𝓝 (o,r)) (𝓝 0) := hZero ▸ he.continuousAt.tendsto
  have hRadius (x : X × ℝ) : r - e x ≤ x.2 - dist x.1 o ∧ x.2 + dist x.1 o ≤ r+e x := by
    constructor <;> dsimp only [e] <;>
      linarith only [le_abs_self (x.2-r), neg_abs_le (x.2-r)]
  have hLo (x : X × ℝ) : closedBall o (r-e x) ⊆ closedBall x.1 x.2 := by
    intro y hy
    change dist y x.1 ≤ x.2
    have hY : dist y o ≤ r-e x := hy
    linarith only [dist_triangle y o x.1,dist_comm o x.1,hY,(hRadius x).1]
  have hHi (x : X × ℝ) : closedBall x.1 x.2 ⊆ closedBall o (r+e x) := by
    intro y hy
    change dist y o ≤ r+e x
    have hY : dist y x.1 ≤ x.2 := hy
    linarith only [dist_triangle y x.1 o,hY,(hRadius x).2]
  have hR : ContinuousAt (fun s : ℝ => μ (closedBall o s)) r :=
    (continuous_closedBall_mass_of_sphere_zero μ o (hSphere o)).continuousAt
  have hMinus : Tendsto (fun x : X × ℝ => r-e x) (𝓝 (o,r)) (𝓝 r) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hPlus : Tendsto (fun x : X × ℝ => r+e x) (𝓝 (o,r)) (𝓝 r) := by
    simpa only [add_zero] using tendsto_const_nhds.add h0
  change Tendsto (fun x : X × ℝ => μ (closedBall x.1 x.2)) (𝓝 (o,r)) (𝓝 (μ (closedBall o r)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hR.tendsto.comp hMinus) (hR.tendsto.comp hPlus)
    (Eventually.of_forall fun x => measure_mono (hLo x)) (Eventually.of_forall fun x => measure_mono (hHi x))

theorem continuous_real_closedBall_mass_joint_of_sphere_zero {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (hSphere : ∀ o : X, ∀ r : ℝ, μ (sphere o r) = 0) :
    Continuous (fun x : X × ℝ => (μ (closedBall x.1 x.2)).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hFin : μ (closedBall x.1 x.2) ≠ ⊤ := (isCompact_closedBall x.1 x.2).measure_lt_top.ne
  have hAt : Tendsto (fun y : X × ℝ => μ (closedBall y.1 y.2)) (𝓝 x) (𝓝 (μ (closedBall x.1 x.2))) :=
    (continuous_closedBall_mass_joint_of_sphere_zero μ hSphere).continuousAt
  exact (ENNReal.continuousAt_toReal hFin).tendsto.comp hAt

end WP.V5.MeasuredGeometry

namespace WP.Geometry.HyperbolicModel.OrbitSurface

open Set Metric MeasureTheory
open scoped ENNReal NNReal Topology UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Literal prelimit profile on the entire original quotient. Division by
the prescribed area scale occurs only after taking the actual ball mass. -/
def fullAreaProfile (o : OrbitSurface Γ) (L v : ℝ) : C(ℝ≥0,ℝ) :=
  ⟨fun r => (area Γ (closedBall o (L * r))).toReal / (v*L^4),
    ((WP.V5.MeasuredGeometry.continuous_real_closedBall_mass_of_sphere_zero (area Γ) o
      (area_sphere_zero Γ o)).comp (continuous_const.mul continuous_subtype_val)).div_const _⟩

@[simp] theorem fullAreaProfile_apply (o : OrbitSurface Γ) (L v : ℝ) (r : ℝ≥0) :
    fullAreaProfile Γ o L v r = (area Γ (closedBall o (L*r))).toReal / (v*L^4) := rfl

theorem fullAreaProfile_monotone (o : OrbitSurface Γ) {L v : ℝ} (hL : 0 ≤ L) (hv : 0 ≤ v) :
    Monotone (fullAreaProfile Γ o L v) := by
  intro r s hrs
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (area_closedBall_ne_top Γ o _) ?_) (by positivity)
  exact measure_mono (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hrs hL))

theorem fullAreaProfile_pos (o : OrbitSurface Γ) {L v : ℝ} (hL : 0 < L) (hv : 0 < v)
    {r : ℝ≥0} (hr : 0 < r) : 0 < fullAreaProfile Γ o L v r := by
  exact div_pos
    (ENNReal.toReal_pos (area_closedBall_pos Γ o (mul_pos hL hr)).ne' (area_closedBall_ne_top Γ o _))
    (by positivity)

theorem continuous_fullAreaProfile_root_radius (L v : ℝ) :
    Continuous (fun x : OrbitSurface Γ × ℝ≥0 => fullAreaProfile Γ x.1 L v x.2) := by
  change Continuous (fun x : OrbitSurface Γ × ℝ≥0 =>
    (area Γ (closedBall x.1 (L * x.2))).toReal / (v*L^4))
  apply Continuous.div_const
  exact (WP.V5.MeasuredGeometry.continuous_real_closedBall_mass_joint_of_sphere_zero
    (area Γ) (area_sphere_zero Γ)).comp
    (continuous_fst.prodMk (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))

end WP.Geometry.HyperbolicModel.OrbitSurface
