import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOrdinaryProxyCompactness
import Mathlib.MeasureTheory.Measure.Tight

/-! An almost sure common contour coupling gives tightness of the
genuine finite distance readout laws. Countable deterministic covers
make the compact set in the tightness assertion non-random. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling

theorem all_marginals_tight_of_ae_compact_range
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : ℕ → Ω → X) (hY : ∀ n, Measurable (Y n))
    (hPre : ∀ᵐ x ∂μ, IsCompact (closure (range (fun n => Y n x)))) :
    IsTightMeasureSet (range (fun n => μ.map (Y n))) := by
  classical
  let r (m : ℕ) := 1/((m:ℝ)+1)
  have hr (m : ℕ) : 0 < r m := by dsimp [r]; positivity
  have hrLim : Tendsto r atTop (𝓝 0) := by
    simp only [r,one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let K (m k : ℕ) : Set X := ⋃ i ∈ Finset.range k, Metric.closedBall (denseSeq X i) (r m)
  let E (m k : ℕ) : Set Ω := ⋂ n, Y n ⁻¹' K m k
  have hClosed (m k : ℕ) : IsClosed (K m k) := isClosed_biUnion_finset fun _ _ => Metric.isClosed_closedBall
  have hMeas (m k : ℕ) : MeasurableSet (E m k) :=
    MeasurableSet.iInter fun n => (hY n) (hClosed m k).measurableSet
  have hMono (m : ℕ) : Monotone (E m) := by
    intro k l hkl x hx
    apply mem_iInter.mpr
    intro n
    obtain ⟨i,hi,hD⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n : Y n x ∈ K m k)
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hkl),hD⟩
  have hExhaust (m : ℕ) : ∀ᵐ x ∂μ, x ∈ ⋃ k, E m k := by
    filter_upwards [hPre] with x hx
    have hOpenCover : closure (range (fun n => Y n x)) ⊆ ⋃ i, Metric.ball (denseSeq X i) (r m) := by
      intro y _
      obtain ⟨i,hi⟩ := (denseRange_denseSeq X).exists_mem_open Metric.isOpen_ball
        ⟨y,Metric.mem_ball_self (hr m)⟩
      exact mem_iUnion.mpr ⟨i,Metric.mem_ball.mpr (by simpa only [dist_comm] using Metric.mem_ball.mp hi)⟩
    obtain ⟨idx,hIdx⟩ := hx.elim_finite_subcover (fun i => Metric.ball (denseSeq X i) (r m))
      (fun _ => Metric.isOpen_ball) hOpenCover
    refine mem_iUnion.mpr ⟨idx.sup id+1,mem_iInter.mpr fun n => ?_⟩
    obtain ⟨i,hi,hDist⟩ := mem_iUnion₂.mp (hIdx (subset_closure (mem_range_self n)))
    refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)),?_⟩
    exact Metric.ball_subset_closedBall hDist
  have hMass (m : ℕ) : μ (⋂ k, (E m k)ᶜ) = 0 := by
    have h := hExhaust m
    rw [ae_iff] at h
    change μ ((⋃ k, E m k)ᶜ) = 0 at h
    rwa [compl_iUnion] at h
  have hDecay (m : ℕ) : Tendsto (fun k => μ ((E m k)ᶜ)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ:=μ) (s:=fun k => (E m k)ᶜ)
      (fun k => (hMeas m k).compl.nullMeasurableSet)
      (fun _ _ h => compl_subset_compl.mpr (hMono m h)) ⟨0,measure_ne_top _ _⟩
    simpa only [Function.comp_def,hMass] using h
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  let δ (m : ℕ) := ε*((2:ℝ≥0∞)⁻¹)^(m+1)
  have hδ (m : ℕ) : 0 < δ m :=
    ENNReal.mul_pos hε.ne' ((ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _).ne')
  have hSum : (∑' m, δ m) = ε := by
    have happ : (∑' m : ℕ, ((2:ℝ≥0∞)⁻¹)^(m+1)) = 1 := by
      rw [ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv,
        ENNReal.inv_mul_cancel (by simp) (by simp)]
    simp only [δ,ENNReal.tsum_mul_left,happ,mul_one]
  have hN (m : ℕ) : ∃ k, μ ((E m k)ᶜ) ≤ δ m := by
    obtain ⟨k,hk⟩ := ((hDecay m).eventually (Iio_mem_nhds (hδ m))).exists
    exact ⟨k,(show μ ((E m k)ᶜ) < δ m from hk).le⟩
  choose k hk using hN
  let A := ⋂ m, K m (k m)
  have hAClosed : IsClosed A := isClosed_iInter fun m => hClosed m (k m)
  have hATB : TotallyBounded A := by
    apply Metric.totallyBounded_iff.mpr
    intro η hη
    obtain ⟨m,hm⟩ := (hrLim.eventually (Iio_mem_nhds hη)).exists
    let centers : Set X := denseSeq X '' (Finset.range (k m) : Set ℕ)
    refine ⟨centers,(Finset.range (k m)).finite_toSet.image _,fun y hy => ?_⟩
    obtain ⟨i,hi,hball⟩ := mem_iUnion₂.mp (mem_iInter.mp hy m : y ∈ K m (k m))
    exact mem_iUnion₂.mpr ⟨denseSeq X i,mem_image_of_mem _ hi,
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hball).trans_lt hm)⟩
  refine ⟨A,hATB.isCompact_of_isClosed hAClosed,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply (hY n) hAClosed.measurableSet.compl]
  have hSub : Y n ⁻¹' Aᶜ ⊆ ⋃ m, (E m (k m))ᶜ := by
    intro x hx
    apply mem_iUnion.mpr
    change Y n x ∉ ⋂ m, K m (k m) at hx
    obtain ⟨m,hm⟩ := not_forall.mp (fun he => hx (mem_iInter.mpr he))
    exact ⟨m,fun he => hm (mem_iInter.mp he n)⟩
  exact (measure_mono hSub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum hk).trans_eq hSum))

/-- On an actual cofinal strict-tree label coupling the continuous
finite WP distance readout laws are tight. The original two-coordinate
oscillation is the only geometric estimate used. -/
theorem actual_ordinary_proxy_laws_tight_of_same_label_limit
    (F : ClassicalFiniteGeometrySource) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (Z : Ω → C(ℝ,ℝ))
    (h : ∀ᵐ w ∂μ, (∀ n, (tree n w).val.1.numLeaves = size n) ∧
      (∀ᶠ n in atTop, OriginalFiniteContourPathGood (size n) (tree n w)) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
        |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n w) s-Z w s| < ε) :
    let _ : MeasurableSpace C(I×I,ℝ) := borel C(I×I,ℝ)
    IsTightMeasureSet (range (fun n => μ.map (fun w => continuousActualOrdinaryProxyDistance F (size n) (tree n w)))) := by
  let : MeasurableSpace C(I×I,ℝ) := borel C(I×I,ℝ)
  let : BorelSpace C(I×I,ℝ) := ⟨rfl⟩
  let Y (n : ℕ) (w : Ω) := continuousActualOrdinaryProxyDistance F (size n) (tree n w)
  have hY (n : ℕ) : Measurable (Y n) := (measurable_continuousActualOrdinaryProxyDistance F _).comp (hTree n)
  apply all_marginals_tight_of_ae_compact_range μ Y hY
  filter_upwards [h] with w hw
  obtain ⟨hN,hG,hL⟩ := hw
  have hSize' : Tendsto (fun n => (tree n w).val.1.numLeaves) atTop atTop := by simpa only [hN] using hSize
  have hT := actual_ordinary_proxy_continuous_precompact F (fun n => tree n w) hSize'
    (by simpa only [hN] using hG) (Z w) (by simpa only [hN] using hL)
  simpa only [Y,hN] using hT

/-- Append the genuine physical distance to the jointly tight
observed height/label pair on the same original size-conditioned
sample. The marginals are formed from the same maps and source. -/
theorem actual_ordinary_joint_proxy_laws_tight
    (F : ClassicalFiniteGeometrySource)
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [TopologicalSpace Y]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (YAt : ℕ → Ω → Y) (hY : ∀ n, Measurable (YAt n))
    (hYTight : IsTightMeasureSet (range (fun n => μ.map (YAt n))))
    (Z : Ω → C(ℝ,ℝ))
    (h : ∀ᵐ w ∂μ, (∀ n, (tree n w).val.1.numLeaves = size n) ∧
      (∀ᶠ n in atTop, OriginalFiniteContourPathGood (size n) (tree n w)) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
        |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n w) s-Z w s| < ε) :
    let _ : MeasurableSpace C(I×I,ℝ) := borel C(I×I,ℝ)
    IsTightMeasureSet (range (fun n => μ.map
      (fun w => (YAt n w,continuousActualOrdinaryProxyDistance F (size n) (tree n w))))) := by
  let : MeasurableSpace C(I×I,ℝ) := borel C(I×I,ℝ)
  let D (n : ℕ) (w : Ω) := continuousActualOrdinaryProxyDistance F (size n) (tree n w)
  have hD (n : ℕ) : Measurable (D n) := (measurable_continuousActualOrdinaryProxyDistance F _).comp (hTree n)
  refine IsTightMeasureSet.prodMk (hYTight.subset ?_) ?_
  · rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(Measure.fst_map_prodMk (hY n) (hD n)).symm⟩
  · have hT := actual_ordinary_proxy_laws_tight_of_same_label_limit F μ size hSize tree hTree Z h
    apply hT.subset
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(Measure.snd_map_prodMk (hY n) (hD n)).symm⟩

end WP.V5.Brownian.BC
