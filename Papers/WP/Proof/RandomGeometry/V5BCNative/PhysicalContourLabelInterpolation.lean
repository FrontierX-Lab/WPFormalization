import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOrdinaryProxyInterpolation

/-! Continuous observations of BC's original contour labels. The two
time arguments of the common net are used with the second coordinate
fixed at the left endpoint. No edge or vertex label is independently
selected. A uniform raw label limit gives a vanishing interpolation error. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
open Set Filter MeasureTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC

open Common WPQStarClassCoupling

private def ordinaryClockEmbedding : C(I,I×I) :=
  ⟨fun u => (u,0),continuous_id.prodMk continuous_const⟩

/-- Continuous sample of the literal scaled ordinary BC edge-label
path. The scaling is the original `(N+1)^(-1/4)`. -/
def continuousActualOrdinaryLabelPath (n : ℕ) (t : StrictFiniteTree 0) : C(I,ℝ) :=
  (ordinaryClockNetInterpolation n
    (fun p => ((n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue t p.1)).comp ordinaryClockEmbedding

theorem measurable_continuousActualOrdinaryLabelPath (n : ℕ) :
    @Measurable (StrictFiniteTree 0) C(I,ℝ) inferInstance (borel C(I,ℝ))
      (continuousActualOrdinaryLabelPath n) := by
  let : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
  let : BorelSpace C(I,ℝ) := ⟨rfl⟩
  let : MeasurableSpace C(I×I,ℝ) := borel C(I×I,ℝ)
  let : BorelSpace C(I×I,ℝ) := ⟨rfl⟩
  let up (g : C(I×I,ℝ)) := g.comp ordinaryClockEmbedding
  have hUp : Continuous up := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [NNReal.coe_one,one_mul]
    exact (ContinuousMap.dist_le (dist_nonneg : 0 ≤ dist f g)).mpr
      (fun s => ContinuousMap.dist_apply_le_dist (ordinaryClockEmbedding s))
  let d (t : StrictFiniteTree 0) (p : I×I) :=
    ((n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue t p.1
  have hd (q : I×I) : Measurable (fun t : StrictFiniteTree 0 => d t q) := by
    let read (p : StrictFiniteTree 0×I) := actualOrdinaryContourLabelValue p.1 p.2
    let data (t : StrictFiniteTree 0) := (t,q.1)
    have hR : Measurable read := measurable_actualOrdinaryContourLabelValue
    have hD : Measurable data := measurable_id.prodMk measurable_const
    change Measurable (fun t => ((n:ℝ)+1)^(-(1/4:ℝ))*(read ∘ data) t)
    exact (hR.comp hD).const_mul _
  have hN : Measurable (fun t => ordinaryClockNetInterpolation n (d t)) :=
    measurable_ordinaryClockNetInterpolation n d hd
  change Measurable (up ∘ fun t => ordinaryClockNetInterpolation n (d t))
  exact hUp.measurable.comp hN

/-- Purely deterministic interpolation error for the literal step label.
The bound retains the ordinary clock and the actual given label values. -/
theorem continuous_actual_ordinary_label_error
    (n : ℕ) (t : StrictFiniteTree 0) (ε : ℝ)
    (hOsc : ∀ s u : I, dist s u < 1/((n:ℝ)+1) →
      |((n:ℝ)+1)^(-(1/4:ℝ))*(actualOrdinaryContourLabelValue t s-
        actualOrdinaryContourLabelValue t u)| ≤ ε) :
    ∀ s : I, |continuousActualOrdinaryLabelPath n t s -
      ((n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue t s| ≤ ε := by
  let d (p : I×I) := ((n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue t p.1
  have hd (p q : I×I) (hpq : dist p q < 1/((n:ℝ)+1)) : |d p-d q| ≤ ε := by
    have h := le_max_left (dist p.1 q.1) (dist p.2 q.2)
    have h' : dist p.1 q.1 < 1/((n:ℝ)+1) := h.trans_lt (by simpa only [Prod.dist_eq] using hpq)
    unfold d
    rw [←mul_sub]
    exact hOsc p.1 q.1 h'
  intro s
  exact ordinary_clock_net_interpolation_error n d ε hd (ordinaryClockEmbedding s)

/-- Any uniform BC Theorem 24 realization of the step labels already
supplies a vanishing error between the continuous and raw readings. -/
theorem actual_ordinary_label_interpolation_uniform_error
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (Z : C(ℝ,ℝ))
    (H : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε) :
    let N (n : ℕ) := (tree n).val.1.numLeaves
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |continuousActualOrdinaryLabelPath (N n) (tree n) s-
        ((N n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s| < ε := by
  intro N ε hε
  let a (n : ℕ) := ((N n:ℝ)+1)^(-(1/4:ℝ))
  have hC : Continuous (fun s : I => Z s) := Z.continuous.comp continuous_subtype_val
  have hZ := CompactSpace.uniformContinuous_of_continuous hC
  obtain ⟨r,hr,hOsc⟩ := Metric.uniformContinuous_iff.mp hZ (ε/8) (by positivity)
  have hX : Tendsto (fun n => (N n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hSize)
  have hRadius : Tendsto (fun n => 1/((N n:ℝ)+1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hX
  filter_upwards [H (ε/8) (by positivity),hRadius.eventually (Iio_mem_nhds hr)] with n hL hR
  intro s
  refine (continuous_actual_ordinary_label_error (N n) (tree n) (ε/2) ?_ s).trans_lt (half_lt_self hε)
  intro p q hpq
  have hPQ : dist p q < r := hpq.trans hR
  have hZ₀ := hOsc hPQ
  change dist (Z p) (Z q) < ε/8 at hZ₀
  rw [Real.dist_eq] at hZ₀
  have h₁ := hL p
  have h₂ := hL q
  let ℓ (u : I) := a n*actualOrdinaryContourLabelValue (tree n) u
  have hA := abs_sub_le (ℓ p) (Z p) (ℓ q)
  have hB := abs_sub_le (Z p) (Z q) (ℓ q)
  change |ℓ p-Z p| < ε/8 at h₁
  change |ℓ q-Z q| < ε/8 at h₂
  rw [abs_sub_comm] at h₂
  change |a n*(actualOrdinaryContourLabelValue (tree n) p-actualOrdinaryContourLabelValue (tree n) q)| ≤ _
  rw [mul_sub]
  change |ℓ p-ℓ q| ≤ _
  linarith only [hA,hB,h₁,h₂,hZ₀,hε]

/-- The deterministic continuous observations converge in the uniform
topology to the same continuous label path as the original step labels. -/
theorem actual_ordinary_interpolated_labels_tendsto
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (Z : C(ℝ,ℝ))
    (H : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε) :
    Tendsto (fun n => continuousActualOrdinaryLabelPath (tree n).val.1.numLeaves (tree n)) atTop
      (𝓝 (Z.comp ⟨Subtype.val,continuous_subtype_val⟩)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : 0 < ε/3 := by positivity
  filter_upwards [actual_ordinary_label_interpolation_uniform_error tree hSize Z H (ε/3) hh,
    H (ε/3) hh] with n hE hL
  let f := continuousActualOrdinaryLabelPath (tree n).val.1.numLeaves (tree n)
  let g : C(I,ℝ) := Z.comp ⟨Subtype.val,continuous_subtype_val⟩
  change dist f g < ε
  have hD : dist f g ≤ 2*ε/3 := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro s
    rw [Real.dist_eq]
    let raw := (((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s
    have hES : |f s-raw| < ε/3 := hE s
    have hLS : |raw-g s| < ε/3 := hL s
    exact (abs_sub_le (f s) raw (g s)).trans (by linarith only [hES,hLS])
  linarith only [hD,hε]

end WP.V5.Brownian.BC
