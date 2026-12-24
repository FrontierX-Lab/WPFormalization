import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact

/-! Integrating a one-sided metric speed bound without differentiating
the nonsmooth distance-to-the-start function. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped Topology Interval

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

private theorem endpoint_le_of_right_local_order (F : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hCont : ContinuousOn F (Icc a b))
    (hLocal : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, F s ≤ F t) :
    F b ≤ F a := by
  let X := Icc a b
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set X := {t | F t.val ≤ F a}
  have hSClosed : IsClosed S :=
    isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hCont)
  have hSNonempty : S.Nonempty := ⟨⟨a,le_rfl,hab⟩,by change F a ≤ F a; exact le_rfl⟩
  obtain ⟨t, htS, htMax⟩ := hSClosed.isCompact.exists_isMaxOn hSNonempty
    (continuous_subtype_val : Continuous (fun t : X => t.val)).continuousOn
  have htEnd : t.val = b := by
    by_contra hne
    have htb : t.val < b := lt_of_le_of_ne t.property.2 hne
    have hLower : ∀ᶠ u : ℝ in 𝓝[>] t.val, t.val < u := eventually_mem_nhdsWithin
    have hUpper : ∀ᶠ u : ℝ in 𝓝[>] t.val, u < b :=
      nhdsWithin_le_nhds (gt_mem_nhds htb)
    obtain ⟨u, hu₁, hu₂, hDec⟩ := (hLower.and (hUpper.and (hLocal _ ⟨t.property.1,htb⟩))).exists
    let u' : X := ⟨u,t.property.1.trans hu₁.le,hu₂.le⟩
    have huS : u' ∈ S := hDec.trans htS
    exact hu₁.not_ge (htMax huS)
  simpa only [S,mem_ofPred_eq,htEnd] using htS

/-- A scalar upper bound on right increments integrates to a bound
between the endpoints, without differentiating the scalar observable. -/
theorem sub_le_integral_of_right_increment_bound (f g : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : Continuous g)
    (hSpeed : ∀ t ∈ Ico a b, ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      f s - f t ≤ (g t + ε) * (s - t)) :
    f b - f a ≤ ∫ t in a..b, g t := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((b - a) + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let J (s : ℝ) := ∫ t in a..s, (g t + δ)
  have hG : Continuous (fun t => g t + δ) := hg.add continuous_const
  have hJ : Continuous J := intervalIntegral.continuous_primitive
    (fun s t => hG.intervalIntegrable s t) a
  let F (s : ℝ) := f s - J s
  have hF : ContinuousOn F (Icc a b) := hf.sub hJ.continuousOn
  have hBound := endpoint_le_of_right_local_order F hab hF (by
    intro t ht
    have hDerivative : HasDerivAt J (g t + δ) t := intervalIntegral.integral_hasDerivAt_right
      (hG.intervalIntegrable _ _) hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
    have hT : Tendsto (slope J t) (𝓝[>] t) (𝓝 (g t + δ)) :=
      hDerivative.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ hs => hs.ne')
    have hSlope : ∀ᶠ s in 𝓝[>] t, g t + δ / 2 < slope J t s :=
      hT.eventually (lt_mem_nhds (by linarith))
    have hRight : ∀ᶠ s : ℝ in 𝓝[>] t, t < s := eventually_mem_nhdsWithin
    filter_upwards [hRight,hSlope,hSpeed t ht (δ / 2) (half_pos hδ)] with s hs hSl hDist
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hs)] at hSl
    dsimp [F]
    linarith)
  have hFa : F a = f a := by simp [F,J]
  rw [hFa] at hBound
  have hEnd : f b - f a ≤ J b := by
    change f b - J b ≤ f a at hBound
    linarith
  have hJb : J b = (∫ t in a..b, g t) + (b - a) * δ := by
    unfold J
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
  rw [hJb] at hEnd
  apply hEnd.trans
  have hError : (b - a) * δ ≤ ε := by
    have : (b - a) / ((b - a) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc
      _ = ε * ((b - a) / ((b - a) + 1)) := by dsimp [δ]; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left this hε.le
      _ = _ := mul_one _
  linarith

/-- Integrate an upper bound on the infinitesimal metric displacement.
The curve only needs to be continuous on the segment in question. -/
theorem dist_le_integral_of_right_speed_bound {Y : Type*} [PseudoMetricSpace Y]
    (f : ℝ → Y) (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : Continuous g)
    (hSpeed : ∀ t ∈ Ico a b, ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
      dist (f s) (f t) ≤ (g t + ε) * (s - t)) :
    dist (f b) (f a) ≤ ∫ t in a..b, g t := by
  have hD : ContinuousOn (fun t => dist (f t) (f a)) (Icc a b) :=
    continuous_dist.comp_continuousOn (hf.prodMk continuousOn_const)
  have h := sub_le_integral_of_right_increment_bound _ g hab hD hg (by
    intro t ht ε hε
    filter_upwards [hSpeed t ht ε hε] with s hs
    have ht := dist_triangle (f s) (f t) (f a)
    linarith)
  simpa only [dist_self,sub_zero] using h

end WP.V5.Geometry.ConformalNormal.MetricConstruction
