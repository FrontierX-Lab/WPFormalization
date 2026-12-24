import Papers.WP.Proof.Geometry.V5MeasuredTopologies
import Papers.WP.Proof.Geometry.CompactRadialMeasurability.BallComparison
import Papers.WP.Proof.Geometry.ProperCostIntegrability
import Papers.WP.Proof.Geometry.ProperGHPForgetGP
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Observing ball mass in local pointed GP uses the actual finite
restrictions with their original total mass. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.MeasuredGeometry

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- The GP cost between compact finite-measure spaces controls the absolute
difference of their original total masses. -/
theorem compactGP_controls_total_mass (X Y : CompactPointedMeasured) :
    dist (X.measure univ).toReal (Y.measure univ).toReal ≤ compactGP X.toPointedMeasured Y.toPointedMeasured := by
  apply le_csInf (CompactMeasuredComparison.gp_cost_set_nonempty X Y)
  rintro _ ⟨m,hm,rfl⟩
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := RadialClass.originalSumBorel X.toPointedMeasured Y.toPointedMeasured
  obtain ⟨hX,hY⟩ := hm
  let _ : OpensMeasurableSpace (X ⊕ Y) := ⟨by
    change MeasurableSpace.generateFrom {S : Set (X ⊕ Y) | IsOpen S} ≤
      RadialClass.originalSumBorel X.toPointedMeasured Y.toPointedMeasured
    apply MeasurableSpace.generateFrom_le
    intro S hS
    exact RadialClass.originalSumBorel_of_open_preimages X.toPointedMeasured Y.toPointedMeasured S
      (hS.preimage hX.continuous) (hS.preimage hY.continuous)⟩
  let μ := X.measure.map (Sum.inl : X → X ⊕ Y)
  let ν := Y.measure.map (Sum.inr : Y → X ⊕ Y)
  change dist (X.measure univ).toReal (Y.measure univ).toReal ≤
    dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) + levyProkhorovDist μ ν
  have hInl : μ univ = X.measure univ := by
    exact Measure.map_apply (RadialClass.originalSumBorel_inl_measurable _ _) MeasurableSet.univ
  have hInr : ν univ = Y.measure univ := by
    exact Measure.map_apply (RadialClass.originalSumBorel_inr_measurable _ _) MeasurableSet.univ
  have hD : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
  suffices h : dist (X.measure univ).toReal (Y.measure univ).toReal ≤ levyProkhorovDist μ ν from
    h.trans (le_add_of_nonneg_left dist_nonneg)
  by_contra! h
  let ε := (dist (X.measure univ).toReal (Y.measure univ).toReal + levyProkhorovDist μ ν) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have he : levyProkhorovEDist μ ν < ENNReal.ofReal ε := by
    apply (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top μ ν) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hε.le]
    change levyProkhorovDist μ ν < ε
    dsimp [ε]
    linarith
  have h₁ : X.measure univ ≤ Y.measure univ + ENNReal.ofReal ε := by
    rw [←hInl,←hInr]
    exact (left_measure_le_of_levyProkhorovEDist_lt he MeasurableSet.univ).trans
      (add_le_add (measure_mono (Set.subset_univ _)) le_rfl)
  have h₂ : Y.measure univ ≤ X.measure univ + ENNReal.ofReal ε := by
    rw [←hInr,←hInl]
    exact (right_measure_le_of_levyProkhorovEDist_lt he MeasurableSet.univ).trans
      (add_le_add (measure_mono (Set.subset_univ _)) le_rfl)
  have hXfin := measure_ne_top X.measure univ
  have hYfin := measure_ne_top Y.measure univ
  have ha := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hYfin,ENNReal.ofReal_ne_top⟩) h₁
  have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXfin,ENNReal.ofReal_ne_top⟩) h₂
  rw [ENNReal.toReal_add hYfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at ha
  rw [ENNReal.toReal_add hXfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hb
  have hBound : dist (X.measure univ).toReal (Y.measure univ).toReal ≤ ε := by
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  dsimp [ε] at hBound
  linarith

private theorem proper_closedBall_total_mass (X : ProperPointedMeasured) (r : ℝ≥0) :
    (X.closedBall r).measure univ = X.measure (closedBall X.root (r:ℝ)) := by
  have h := congrArg (fun (μ : Measure X) => μ univ) (closedBallSpace_measure X.toPointedMeasured r)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply_univ] at h
  exact h

private theorem capped_localGP_interval_lower (X Y : ProperPointedMeasured)
    {a b η : ℝ} (ha : 0 ≤ a) (hab : a < b) (hη : 0 ≤ η)
    (h : ∀ s ∈ Ioo a b, η ≤ compactGP (closedBallSpace X.toPointedMeasured s.toNNReal)
      (closedBallSpace Y.toPointedMeasured s.toNNReal)) :
    Real.exp (-b) * min 1 η * (b - a) ≤ localGP X Y := by
  let f (s : ℝ) := Real.exp (-s) * min 1
    (compactGP (closedBallSpace X.toPointedMeasured s.toNNReal)
      (closedBallSpace Y.toPointedMeasured s.toNNReal))
  let k := Real.exp (-b) * min 1 η
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hs => ha.trans_lt hs.1
  have hf : IntegrableOn f (Ioi 0) volume := ProperCosts.ball_gp_integrable X Y
  have hk : IntegrableOn (fun _ : ℝ => k) (Ioo a b) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  calc
    Real.exp (-b) * min 1 η * (b-a) = ∫ _ : ℝ in Ioo a b, k := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
      simp only [smul_eq_mul, k, mul_comm]
    _ ≤ ∫ s : ℝ in Ioo a b, f s := by
      apply setIntegral_mono_on hk (hf.mono_set hsub) measurableSet_Ioo
      intro s hs
      exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hs.2.le))
        (min_le_min_left _ (h s hs)) (le_min zero_le_one hη) (Real.exp_pos _).le
    _ ≤ localGP X Y := by
      unfold localGP
      apply setIntegral_mono_set hf
      · refine ae_of_all _ (fun s => mul_nonneg (Real.exp_pos _).le (le_min zero_le_one ?_))
        exact CompactMeasuredComparison.compactGP_nonneg (X.closedBall s.toNNReal) (Y.closedBall s.toNNReal)
      · exact Filter.Eventually.of_forall hsub

/-- The scalar observation needed for radial profiles follows directly from
the integrated local GP cost. A discrepancy at a continuity radius persists
on a one-sided radial interval by monotonicity. -/
theorem proper_ball_mass_tendsto_of_localGP_of_continuousAt (Xn : ℕ → ProperPointedMeasured)
    (X : ProperPointedMeasured) (hGP : Tendsto (fun n => localGP (Xn n) X) atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r)
    (hC : ContinuousAt (fun s : ℝ => (X.measure (closedBall X.root s)).toReal) r) :
    Tendsto (fun n => ((Xn n).measure (closedBall (Xn n).root r)).toReal) atTop
      (𝓝 ((X.measure (closedBall X.root r)).toReal)) := by
  let mass (Z : ProperPointedMeasured) (s : ℝ) := (Z.measure (closedBall Z.root s)).toReal
  have hMono (Z : ProperPointedMeasured) : Monotone (mass Z) := by
    intro a b hab
    exact ENNReal.toReal_mono (isCompact_closedBall Z.root b).measure_lt_top.ne
      (measure_mono (closedBall_subset_closedBall hab))
  have hCost (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : dist (mass (Xn n) s) (mass X s) ≤
      compactGP (closedBallSpace (Xn n).toPointedMeasured s.toNNReal)
        (closedBallSpace X.toPointedMeasured s.toNNReal) := by
    let t := s.toNNReal
    have ht : (t : ℝ) = s := Real.coe_toNNReal _ hs
    have h := compactGP_controls_total_mass ((Xn n).closedBall t) (X.closedBall t)
    rw [proper_closedBall_total_mass, proper_closedBall_total_mass, ht] at h
    exact h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hδC⟩ := Metric.continuousAt_iff.mp hC (ε/2) (half_pos hε)
  let t := min (r/2) (δ/2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos hδ)
  have htδ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hL : 0 ≤ r-t := by have := min_le_left (r/2) (δ/2); dsimp only [t]; linarith
  have hNear (s : ℝ) (hs₁ : r-t ≤ s) (hs₂ : s ≤ r+t) :
      dist (mass X s) (mass X r) < ε/2 := by
    apply hδC
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  let k := min (Real.exp (-r) * min 1 (ε/2) * (r-(r-t)))
    (Real.exp (-(r+t)) * min 1 (ε/2) * (r+t-r))
  have hk : 0 < k := by
    dsimp only [k]
    have hA : 0 < min 1 (ε/2) := lt_min zero_lt_one (half_pos hε)
    exact lt_min (mul_pos (mul_pos (Real.exp_pos _) hA) (by linarith))
      (mul_pos (mul_pos (Real.exp_pos _) hA) (by linarith))
  filter_upwards [hGP.eventually (gt_mem_nhds hk)] with n hn
  change dist (mass (Xn n) r) (mass X r) < ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · by_contra! h
    have hBound := capped_localGP_interval_lower (Xn n) X hL (show r-t < r by linarith)
      (half_pos hε).le fun s hs => by
      have hnear := hNear s hs.1.le (by linarith [hs.2])
      rw [Real.dist_eq,abs_lt] at hnear
      have hm := hMono (Xn n) hs.2.le
      have hlo : ε/2 ≤ mass X s - mass (Xn n) s := by linarith [hnear.1]
      apply (le_trans hlo _).trans (hCost n (hL.trans hs.1.le))
      rw [Real.dist_eq, abs_sub_comm]
      exact le_abs_self _
    exact (not_lt_of_ge ((min_le_left _ _).trans hBound)) hn
  · by_contra! h
    have hBound := capped_localGP_interval_lower (Xn n) X hr.le (show r < r+t by linarith)
      (half_pos hε).le fun s hs => by
      have hnear := hNear s (by linarith [hs.1]) hs.2.le
      rw [Real.dist_eq,abs_lt] at hnear
      have hm := hMono (Xn n) hs.1.le
      have hlo : ε/2 ≤ mass (Xn n) s - mass X s := by linarith [hnear.2]
      apply (le_trans hlo _).trans (hCost n (hr.le.trans hs.1.le))
      rw [Real.dist_eq]
      exact le_abs_self _
    exact (not_lt_of_ge ((min_le_right _ _).trans hBound)) hn

/-- Local GP convergence supplies the original scalar mass at every
positive radius with zero limiting sphere mass, by the usual GP endpoint. -/
theorem proper_ball_mass_tendsto_of_localGP (Xn : ℕ → ProperPointedMeasured)
    (X : ProperPointedMeasured) (hGP : Tendsto (fun n => localGP (Xn n) X) atTop (𝓝 0))
    (r : ℝ≥0) (hr : 0 < r) (hNull : NullRadialBoundary X.toPointedMeasured r) :
    Tendsto (fun n => ((Xn n).measure (closedBall (Xn n).root (r:ℝ))).toReal) atTop
      (𝓝 ((X.measure (closedBall X.root (r:ℝ))).toReal)) := by
  have h := (localGP_iff_null_sphere_ball_convergence Xn X).mp hGP r hr hNull
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun n => dist_nonneg) ?_ h
  intro n
  have hb := compactGP_controls_total_mass ((Xn n).closedBall r) (X.closedBall r)
  rw [proper_closedBall_total_mass,proper_closedBall_total_mass] at hb
  exact hb

/-- The mass of a fixed closed ball on a proper rooted GP class. Adding
or removing null geometry away from the root preserves this mass. -/
def properGPClosedBallMass (r : ℝ≥0) : ProperGP → ℝ :=
  Quot.lift (fun X : ProperPointedMeasured => (X.measure (closedBall X.root (r:ℝ))).toReal)
    (fun X Y h => by
      have hZ (Z : ProperPointedMeasured) :
          ((ProperGPSupport.supportCarrier Z).closedBall r).measure univ = Z.measure (closedBall Z.root (r:ℝ)) := by
        have hMap := congrArg (fun μ : Measure (closedBall Z.root (r:ℝ)) => μ univ)
          (ProperGPSupport.supportBallInclusion_measure Z r)
        rw [Measure.map_apply (ProperGPSupport.supportBallInclusion_isometry Z r).continuous.measurable
          MeasurableSet.univ,Set.preimage_univ] at hMap
        exact hMap.trans (proper_closedBall_total_mass Z r)
      have hm := (ProperGPSupport.supportCarrier_measured_iff X Y).mpr h
      obtain ⟨e,_,he⟩ := ProperZero.measured_closedBall hm r
      let Xr := (ProperGPSupport.supportCarrier X).closedBall r
      let Yr := (ProperGPSupport.supportCarrier Y).closedBall r
      let f : Xr → Yr := e
      have hf : Measurable f := e.continuous.measurable
      have hMap : (Xr.measure.map f) univ = Yr.measure univ := congrArg (fun μ : Measure Yr => μ univ) he
      rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ] at hMap
      change ((ProperGPSupport.supportCarrier X).closedBall r).measure univ =
        ((ProperGPSupport.supportCarrier Y).closedBall r).measure univ at hMap
      rw [hZ X,hZ Y] at hMap
      exact congrArg ENNReal.toReal hMap)

@[simp] theorem properGPClosedBallMass_toProperGP (X : ProperPointedMeasured) (r : ℝ≥0) :
    properGPClosedBallMass r (toProperGP X) = (X.measure (closedBall X.root (r:ℝ))).toReal := rfl

/-- The original locally finite mass of a proper closed ball is right-continuous
without a zero-boundary hypothesis. -/
private theorem proper_closedBall_mass_tendsto_right (X : ProperPointedMeasured) (r : ℝ) :
    Tendsto (fun s : ℝ => (X.measure (closedBall X.root s)).toReal) (𝓝[>] r)
      (𝓝 ((X.measure (closedBall X.root r)).toReal)) := by
  have h := tendsto_measure_biInter_gt (μ := X.measure) (s := fun t : ℝ => closedBall X.root t)
    (a := r) (fun _ _ => isClosed_closedBall.nullMeasurableSet)
    (fun _ _ _ h => closedBall_subset_closedBall h)
    ⟨r+1,by linarith,(isCompact_closedBall X.root (r+1)).measure_lt_top.ne⟩
  rw [Metric.biInter_gt_closedBall] at h
  exact (ENNReal.continuousAt_toReal (isCompact_closedBall X.root r).measure_lt_top.ne).tendsto.comp h

/-- The ball mass at every fixed radius, including zero and radii of
positive boundary mass, is upper semicontinuous for the original local GP
metric. A strict discrepancy persists on an interval to the right. -/
theorem properGPClosedBallMass_upperSemicontinuous (r : ℝ≥0) :
    UpperSemicontinuous (properGPClosedBallMass r) := by
  let _ : MetricSpace ProperGP := properGPClassMetric
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro a
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  induction q using Quot.ind with
  | mk X =>
    change properGPClosedBallMass r (toProperGP X) < a at hq
    rw [properGPClosedBallMass_toProperGP] at hq
    let mass (Z : ProperPointedMeasured) (t : ℝ) := (Z.measure (closedBall Z.root t)).toReal
    have hMono (Z : ProperPointedMeasured) : Monotone (mass Z) := fun _ b hab =>
      ENNReal.toReal_mono (isCompact_closedBall Z.root b).measure_lt_top.ne
        (measure_mono (closedBall_subset_closedBall hab))
    let d : ℝ := (a-mass X r)/2
    have hd : 0 < d := by dsimp [d,mass]; linarith
    have hMargin : mass X r < a-d := by dsimp [d]; change mass X r < a at hq; linarith
    have hRight := (proper_closedBall_mass_tendsto_right X r).eventually (Iio_mem_nhds hMargin)
    have hPos : ∀ᶠ b : ℝ in 𝓝[>] (r:ℝ), (r:ℝ) < b := self_mem_nhdsWithin
    obtain ⟨b,hb,hMass⟩ := (hPos.and hRight).exists
    let k : ℝ := Real.exp (-b) * min 1 d * (b-r)
    have hk : 0 < k := mul_pos (mul_pos (Real.exp_pos _) (lt_min zero_lt_one hd)) (sub_pos.mpr hb)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (toProperGP X) hk) ?_
    intro q hqn
    induction q using Quot.ind with
    | mk Y =>
      change dist (toProperGP Y) (toProperGP X) < k at hqn
      change localGPDistance (toProperGP Y) (toProperGP X) < k at hqn
      rw [ProperGPSupport.properGP_representative_inf_eq] at hqn
      change properGPClosedBallMass r (toProperGP Y) < a
      rw [properGPClosedBallMass_toProperGP]
      by_contra! hY
      have hLower := capped_localGP_interval_lower Y X r.coe_nonneg hb hd.le (fun s hs => by
        have hs0 : 0 ≤ s := r.coe_nonneg.trans hs.1.le
        have hY' : a ≤ mass Y s := hY.trans (hMono Y hs.1.le)
        have hX' : mass X s < a-d := (hMono X hs.2.le).trans_lt hMass
        have hCost := compactGP_controls_total_mass (Y.closedBall s.toNNReal) (X.closedBall s.toNNReal)
        rw [proper_closedBall_total_mass,proper_closedBall_total_mass,Real.coe_toNNReal _ hs0] at hCost
        calc
          d ≤ mass Y s - mass X s := by linarith
          _ ≤ dist (mass Y s) (mass X s) := by rw [Real.dist_eq]; exact le_abs_self _
          _ ≤ _ := hCost)
      exact (not_lt_of_ge hLower) hqn

theorem measurable_properGPClosedBallMass (r : ℝ≥0) : Measurable (properGPClosedBallMass r) :=
  (properGPClosedBallMass_upperSemicontinuous r).measurable

end WP.V5.MeasuredGeometry
