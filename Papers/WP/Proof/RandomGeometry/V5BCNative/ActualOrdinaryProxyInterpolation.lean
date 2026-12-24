import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOrdinaryProxyOscillation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteContourProxyBorel

/-! Put the finite physical step-proxy in the separable continuous-map
space using deterministic finite nets of the unchanged ordinary clock. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter MeasureTheory
open scoped Topology unitInterval BigOperators

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling

private def proxyClockRadius (n : ℕ) : ℝ := 1/((n:ℝ)+1)

private theorem proxyClockRadius_pos (n : ℕ) : 0 < proxyClockRadius n := by
  unfold proxyClockRadius
  positivity

private theorem exists_proxyClockCenters (n : ℕ) :
    ∃ A : Finset (I×I), ∀ p : I×I, ∃ q ∈ A, dist p q < proxyClockRadius n := by
  classical
  obtain ⟨A,_,hA,hCover⟩ := (isCompact_univ (X := I×I)).finite_cover_balls (proxyClockRadius_pos n)
  refine ⟨hA.toFinset,fun p => ?_⟩
  have h := hCover (mem_univ p)
  obtain ⟨q,hq,hDist⟩ := mem_iUnion₂.mp h
  exact ⟨q,hA.mem_toFinset.mpr hq,hDist⟩

private def proxyClockCenters (n : ℕ) : Finset (I×I) := (exists_proxyClockCenters n).choose

private def proxyClockBump (n : ℕ) (q p : I×I) : ℝ :=
  max (proxyClockRadius n-dist p q) 0

private theorem proxyClockBump_continuous (n : ℕ) (q : I×I) : Continuous (proxyClockBump n q) :=
  (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const

private def proxyClockBumpTotal (n : ℕ) (p : I×I) : ℝ :=
  ∑ q ∈ proxyClockCenters n, proxyClockBump n q p

private theorem proxyClockBumpTotal_pos (n : ℕ) (p : I×I) : 0 < proxyClockBumpTotal n p := by
  obtain ⟨q,hq,hD⟩ := (exists_proxyClockCenters n).choose_spec p
  have h : 0 < proxyClockBump n q p := (sub_pos.mpr hD).trans_le (le_max_left _ _)
  exact h.trans_le (Finset.single_le_sum (fun a _ => le_max_right (proxyClockRadius n-dist p a) 0) hq)

private def proxyClockWeight (n : ℕ) (q : I×I) : C(I×I,ℝ) :=
  ⟨fun p => proxyClockBump n q p/proxyClockBumpTotal n p,
    (proxyClockBump_continuous n q).div
      (continuous_finsetSum _ fun a _ => proxyClockBump_continuous n a)
      (fun p => (proxyClockBumpTotal_pos n p).ne')⟩

private theorem proxyClockWeight_nonneg (n : ℕ) (q p : I×I) : 0 ≤ proxyClockWeight n q p :=
  div_nonneg (le_max_right _ _) (proxyClockBumpTotal_pos n p).le

private theorem proxyClockWeight_zero (n : ℕ) (q p : I×I) (h : proxyClockRadius n ≤ dist p q) :
    proxyClockWeight n q p = 0 := by
  change max (proxyClockRadius n-dist p q) 0/proxyClockBumpTotal n p = 0
  rw [max_eq_right (sub_nonpos.mpr h),zero_div]

private theorem proxyClockWeight_sum (n : ℕ) (p : I×I) :
    (∑ q ∈ proxyClockCenters n, proxyClockWeight n q p) = 1 := by
  change (∑ q ∈ proxyClockCenters n, proxyClockBump n q p/proxyClockBumpTotal n p) = 1
  rw [←Finset.sum_div]
  exact div_self (proxyClockBumpTotal_pos n p).ne'

/-- The same deterministic contour net interpolates any real readout
of its samples. Normalized weights preserve constants. -/
def ordinaryClockNetInterpolation (n : ℕ) (d : I×I → ℝ) : C(I×I,ℝ) :=
  ∑ q ∈ proxyClockCenters n, d q • proxyClockWeight n q

theorem measurable_ordinaryClockNetInterpolation {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (d : Ω → I×I → ℝ) (hd : ∀ q, Measurable fun w => d w q) :
    @Measurable Ω C(I×I,ℝ) inferInstance (borel C(I×I,ℝ))
      (fun w => ordinaryClockNetInterpolation n (d w)) := by
  let : MeasurableSpace C(I×I,ℝ) := borel C(I×I,ℝ)
  let : BorelSpace C(I×I,ℝ) := ⟨rfl⟩
  unfold ordinaryClockNetInterpolation
  exact Finset.measurable_sum _ fun q _ => (hd q).smul measurable_const

/-- A Borel continuous map obtained from the actual finite proxy sampled
at the deterministic original contour net. Its geometric approximations
are controlled by the two-argument physical oscillation estimate. -/
def continuousActualOrdinaryProxyDistance (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (t : StrictFiniteTree 0) : C(I×I,ℝ) :=
  ordinaryClockNetInterpolation n
    (fun q => ((n:ℝ)+1)^(-(1/4:ℝ))*actualFiniteContourProxyDistance F n t q.1 q.2)

theorem measurable_continuousActualOrdinaryProxyDistance (F : ClassicalFiniteGeometrySource) (n : ℕ) :
    @Measurable (StrictFiniteTree 0) C(I×I,ℝ) inferInstance (borel C(I×I,ℝ))
      (continuousActualOrdinaryProxyDistance F n) := by
  let : MeasurableSpace C(I×I,ℝ) := borel C(I×I,ℝ)
  let : BorelSpace C(I×I,ℝ) := ⟨rfl⟩
  let read (x : StrictFiniteTree 0×(I×I)) := actualFiniteContourProxyDistance F n x.1 x.2.1 x.2.2
  have hRead : Measurable read := measurable_actualFiniteContourProxyDistance F n
  have h (q : I×I) : Measurable (fun t : StrictFiniteTree 0 => actualFiniteContourProxyDistance F n t q.1 q.2) := by
    let atIdx (t : StrictFiniteTree 0) := (t,q)
    have hIdx : Measurable atIdx := measurable_id.prodMk measurable_const
    change Measurable (read ∘ atIdx)
    exact hRead.comp hIdx
  unfold continuousActualOrdinaryProxyDistance
  exact measurable_ordinaryClockNetInterpolation n _ fun q => (h q).const_mul _

/-- Control of local oscillation gives a uniform error bound for the
deterministic contour interpolation on the whole square. -/
theorem ordinary_clock_net_interpolation_error (n : ℕ) (d : I×I → ℝ) (ε : ℝ)
    (hD : ∀ p q : I×I, dist p q < 1/((n:ℝ)+1) → |d p-d q| ≤ ε)
    (p : I×I) : |ordinaryClockNetInterpolation n d p-d p| ≤ ε := by
  let W (q : I×I) := proxyClockWeight n q p
  have hW : (∑ q ∈ proxyClockCenters n, W q) = 1 := proxyClockWeight_sum n p
  have hTerm (q : I×I) : W q * |d q-d p| ≤ W q * ε := by
    by_cases h : dist p q < proxyClockRadius n
    · rw [dist_comm] at h
      exact mul_le_mul_of_nonneg_left (hD q p h) (proxyClockWeight_nonneg n q p)
    · change proxyClockWeight n q p * _ ≤ proxyClockWeight n q p * _
      rw [proxyClockWeight_zero n q p (le_of_not_gt h),zero_mul,zero_mul]
  have hForm : (∑ q ∈ proxyClockCenters n, W q*(d q-d p)) =
      ordinaryClockNetInterpolation n d p-d p := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hW,one_mul]
    simp only [ordinaryClockNetInterpolation,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    simp_rw [show ∀ q, W q*d q = d q*proxyClockWeight n q p from fun q => mul_comm _ _]
  rw [←hForm]
  calc
    _ ≤ ∑ q ∈ proxyClockCenters n, |W q*(d q-d p)| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ q ∈ proxyClockCenters n, W q*|d q-d p| := by
      apply Finset.sum_congr rfl
      intro q _
      rw [abs_mul,abs_of_nonneg (show 0 ≤ W q from proxyClockWeight_nonneg n q p)]
    _ ≤ ∑ q ∈ proxyClockCenters n, W q*ε := Finset.sum_le_sum fun q _ => hTerm q
    _ = ε := by rw [←Finset.sum_mul,hW,one_mul]

/-- The local oscillation estimate for the finite geometric proxy. -/
theorem continuous_actual_ordinary_proxy_error
    (F : ClassicalFiniteGeometrySource) (n : ℕ) (t : StrictFiniteTree 0) (ε : ℝ) :
    let d (q : I×I) := ((n:ℝ)+1)^(-(1/4:ℝ))*actualFiniteContourProxyDistance F n t q.1 q.2
    (∀ p q : I×I, dist p q < proxyClockRadius n → |d p-d q| ≤ ε) →
      ∀ p : I×I, |continuousActualOrdinaryProxyDistance F n t p-d p| ≤ ε := by
  intro d hD p
  exact ordinary_clock_net_interpolation_error n d ε hD p

/-- Along the original good cofinal contour/label source, the proxy
and its Borel continuous readout differ uniformly by a vanishing error. -/
theorem actual_ordinary_proxy_interpolation_uniform_error
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (Z : C(ℝ,ℝ))
    (hLabels : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε) :
    let N (n : ℕ) := (tree n).val.1.numLeaves
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ p : I×I,
      |continuousActualOrdinaryProxyDistance F (N n) (tree n) p-
        ((N n:ℝ)+1)^(-(1/4:ℝ))*actualFiniteContourProxyDistance F (N n) (tree n) p.1 p.2| < ε := by
  intro N ε hε
  obtain ⟨r,hr,hOsc⟩ := actual_ordinary_proxy_eventual_uniform_oscillation F tree hSize hGood Z hLabels
    (ε/2) (half_pos hε)
  have hRadius : Tendsto (fun n => proxyClockRadius (N n)) atTop (𝓝 0) := by
    simp only [proxyClockRadius,one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hSize))
  filter_upwards [hOsc,hRadius.eventually (Iio_mem_nhds hr)] with n hN hR
  intro p
  exact (continuous_actual_ordinary_proxy_error F (N n) (tree n) (ε/2)
    (fun q u h => (hN q u (h.trans hR)).le) p).trans_lt (half_lt_self hε)

end WP.V5.Brownian.BC
