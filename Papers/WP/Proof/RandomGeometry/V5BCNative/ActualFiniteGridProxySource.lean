import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteGridProxy

/-! The almost-sure finite readout of the original BC comparison supplies
the finite proxy error in probability on that same coupled sample. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal unitInterval UpperHalfPlane

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.MeasuredReroot WP.V5.Task2.CriticalMoving.Joint

private abbrev LeafPair (n : ℕ) := Fin (n + 1) × Fin (n + 1)

private def leafScale (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))

private def brownianDistance (code : LifetimeLabelPaths) (s u : I) : ℝ :=
  cWP * (chainEDistance (finiteTreeSame 1 code.1) (finiteCost 1 code.2) s u).toReal

private def leafProxyError (F : ClassicalFiniteGeometrySource) (n : ℕ)
    (t : StrictFiniteTree 0) (code : LifetimeLabelPaths) (p : LeafPair n) : ℝ :=
  let times := actualFiniteContourLeafTimes n t
  let s := times p.1
  let u := times p.2
  |leafScale n * actualFiniteContourProxyDistance F n t s u - brownianDistance code s u|

/-- The finite maximum in the labelled restriction of BC (68), evaluated
on the actual quotient horocycles and the coupled normalized sphere code. -/
def actualFiniteLeafPairProxyError (F : ClassicalFiniteGeometrySource) (n : ℕ)
    (t : StrictFiniteTree 0) (code : LifetimeLabelPaths) : ℝ :=
  ⨆ p : LeafPair n, leafProxyError F n t code p

private def representativeLeafError (F : ClassicalFiniteGeometrySource) (n : ℕ)
    (t : StrictFiniteTree 0) (code : LifetimeLabelPaths) (p : LeafPair n) : ℝ :=
  let times := actualFiniteContourLeafTimes n t
  let s := times p.1
  let u := times p.2
  |leafScale n * orbitDistance (finiteCofiniteGroup F t).val
    (actualFiniteContourLeaf n t s) (actualFiniteContourLeaf n t u) - brownianDistance code s u|

private theorem measurable_representativeLeafError {Ω : Type*} [MeasurableSpace Ω]
    (F : ClassicalFiniteGeometrySource) (n : ℕ) (tree : Ω → StrictFiniteTree 0)
    (hTree : Measurable tree) (code : Ω → LifetimeLabelPaths) (hCode : Measurable code)
    (p : LeafPair n) : Measurable (fun w => representativeLeafError F n (tree w) (code w) p) := by
  have hTime (i : Fin (n + 1)) : Measurable (fun w => actualFiniteContourLeafTimes n (tree w) i) :=
    (measurable_actualFiniteContourLeafTimes n i).comp hTree
  have hLeaf (i : Fin (n + 1)) : Measurable (fun w =>
      actualFiniteContourLeaf n (tree w) (actualFiniteContourLeafTimes n (tree w) i)) := by
    let observation (w : Ω) : StrictFiniteTree 0 × I :=
      (tree w, actualFiniteContourLeafTimes n (tree w) i)
    have hm : Measurable observation := hTree.prodMk (hTime i)
    simpa only [Function.comp_def, observation] using (measurable_actualFiniteContourLeaf n).comp hm
  have hGroup : Measurable (fun w => (finiteCofiniteGroup F (tree w)).val) := by
    simpa only [Function.comp_def] using
      measurable_subtype_coe.comp ((measurable_finiteCofiniteGroup F).comp hTree)
  have hOrbit := WP.V5.Local.BallBorel.measurable_orbitDistance_of_measurable hGroup (hLeaf p.1) (hLeaf p.2)
  have hRead : Measurable (fun w => chainEDistance (finiteTreeSame 1 (code w).1)
      (finiteCost 1 (code w).2) (actualFiniteContourLeafTimes n (tree w) p.1)
      (actualFiniteContourLeafTimes n (tree w) p.2)) := by
    let observation (w : Ω) : MarkedContourPaths 1 :=
      (code w, actualFiniteContourLeafTimes n (tree w) p.1, actualFiniteContourLeafTimes n (tree w) p.2)
    have hm : Measurable observation := hCode.prodMk ((hTime p.1).prodMk (hTime p.2))
    simpa only [Function.comp_def, observation] using (measurable_marked_contour_chainEDistance 1).comp hm
  have hScale : Measurable (fun _ : Ω => leafScale n) := measurable_const
  have hConst : Measurable (fun _ : Ω => cWP) := measurable_const
  unfold representativeLeafError brownianDistance
  dsimp only
  exact ((hScale.mul hOrbit).sub (hConst.mul (ENNReal.measurable_toReal.comp hRead))).abs

private theorem leafPair_errors_within_two (F : ClassicalFiniteGeometrySource) (n : ℕ)
    (tree : StrictFiniteTree 0) (code : LifetimeLabelPaths) (p : LeafPair n) :
    |representativeLeafError F n tree code p - leafProxyError F n tree code p| ≤ 2 * leafScale n := by
  unfold representativeLeafError leafProxyError
  dsimp only
  have hScale : 0 ≤ leafScale n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hAbs : ∀ x y : ℝ, abs (|x| - |y|) ≤ |x - y| := by
    intro x y
    have hxy := abs_sub_le x y 0
    have hyx := abs_sub_le y x 0
    simp only [sub_zero] at hxy hyx
    rw [abs_sub_comm y x] at hyx
    exact abs_le.mpr ⟨by linarith only [hyx], by linarith only [hxy]⟩
  refine (hAbs _ _).trans ?_
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
    abs_of_nonneg hScale, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (actualFiniteContourProxyDistance_error F n tree _ _) hScale

/-- An almost-sure limit for the finite BC proxy maximum yields the exact
deterministic grid bounds and a vanishing error in probability, through the
Borel representatives on the same quotient. -/
theorem actualFiniteLeafPairProxyError_in_probability
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (F : ClassicalFiniteGeometrySource) (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (code : ℕ → Ω → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hBC : ∀ᵐ w ∂Q,
      Tendsto (fun n => actualFiniteLeafPairProxyError F (size n) (tree n w) (code n w))
        atTop (𝓝 0)) :
    ∃ err : ℕ → Ω → ℝ, (∀ n, Measurable (err n)) ∧
      (∀ n w, actualFiniteLeafPairProxyError F (size n) (tree n w) (code n w) ≤ err n w) ∧
      ∀ ε > 0, Tendsto (fun n => Q {w | ε < err n w}) atTop (𝓝 0) := by
  let rep (n : ℕ) (w : Ω) (p : LeafPair (size n)) :=
    representativeLeafError F (size n) (tree n w) (code n w) p
  let proxy (n : ℕ) (w : Ω) (p : LeafPair (size n)) :=
    leafProxyError F (size n) (tree n w) (code n w) p
  let repMax (n : ℕ) (w : Ω) := ⨆ p, rep n w p
  let err (n : ℕ) (w : Ω) := repMax n w + 2 * leafScale (size n)
  have hErr (n : ℕ) : Measurable (err n) := by
    unfold err repMax rep
    exact (Measurable.iSup fun p : LeafPair (size n) =>
      measurable_representativeLeafError F (size n) (tree n) (hTree n) (code n) (hCode n) p).add
      measurable_const
  have hRepBound (n : ℕ) (w : Ω) (p : LeafPair (size n)) : rep n w p ≤ repMax n w :=
    le_ciSup (Set.finite_range (rep n w)).bddAbove p
  have hProxyBound (n : ℕ) (w : Ω) (p : LeafPair (size n)) : proxy n w p ≤ ⨆ i, proxy n w i :=
    le_ciSup (Set.finite_range (proxy n w)).bddAbove p
  have hScale : Tendsto (fun n => 2 * leafScale (size n)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hSize))
    simpa only [leafScale, Function.comp_def, mul_zero] using h.const_mul (2 : ℝ)
  have hNonnegative (n : ℕ) (w : Ω) : 0 ≤ repMax n w := by
    exact (abs_nonneg _).trans (hRepBound n w (0,0))
  have hActual (n : ℕ) (w : Ω) :
      actualFiniteLeafPairProxyError F (size n) (tree n w) (code n w) ≤ err n w := by
    change (⨆ p, proxy n w p) ≤ err n w
    apply ciSup_le
    intro p
    have hDiff := (abs_le.mp (leafPair_errors_within_two F (size n) (tree n w) (code n w) p)).1
    change -(2 * leafScale (size n)) ≤ rep n w p - proxy n w p at hDiff
    change proxy n w p ≤ err n w
    dsimp only [err]
    linarith only [hDiff, hRepBound n w p]
  refine ⟨err, hErr, hActual, ?_⟩
  have hAe : ∀ᵐ w ∂Q, Tendsto (fun n => err n w) atTop (𝓝 0) := by
    filter_upwards [hBC] with w hw
    have hRepUpper (n : ℕ) : repMax n w ≤
        actualFiniteLeafPairProxyError F (size n) (tree n w) (code n w) + 2 * leafScale (size n) := by
      apply ciSup_le
      intro p
      have hDiff := (abs_le.mp (leafPair_errors_within_two F (size n) (tree n w) (code n w) p)).2
      change rep n w p - proxy n w p ≤ 2 * leafScale (size n) at hDiff
      have hBound := hProxyBound n w p
      change proxy n w p ≤ actualFiniteLeafPairProxyError F (size n) (tree n w) (code n w) at hBound
      linarith only [hBound, hDiff]
    have hRep : Tendsto (fun n => repMax n w) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using hw.add hScale) (fun n => hNonnegative n w) hRepUpper
    simpa only [err, add_zero] using hRep.add hScale
  have hMeasure : TendstoInMeasure Q err atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae_of_measurable_edist
      (fun n => (hErr n).edist measurable_const) hAe
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hMeasure (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)) (fun _ => bot_le)
  intro n
  apply measure_mono
  intro w hw
  change ε < err n w at hw
  change ENNReal.ofReal ε ≤ edist (err n w) (0 : ℝ)
  rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (hε.le.trans hw.le)]
  exact ENNReal.ofReal_le_ofReal hw.le

/-- The two actual BC comparison coordinates give the full distortion
estimate on each coupled subsequence of the original finite marked law. -/
theorem actualFiniteContourLeaf_distortion_of_coupled_proxy_limit
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (tree : ℕ → Ω → StrictFiniteTree 0)
    (code : ℕ → Ω → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hLaw : ∀ n, Q.map (code n) = S.toMeasure)
    (hTree : ∀ n, Measurable (tree n))
    (hTreeSize : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, (tree n w).val.1.numLeaves = size n)
    (heightLimit : Ω → C(I, ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val)
      atTop (𝓝 (heightLimit w)))
    (hProxy : ∀ᵐ w ∂Q,
      Tendsto (fun n => actualFiniteLeafPairProxyError F (size n) (tree n w) (code n w))
        atTop (𝓝 0)) :
    let scale (n : ℕ) := ((size n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
    let brownian (n : ℕ) (w : Ω) (s u : I) :=
      cWP * (chainEDistance (finiteTreeSame 1 (code n w).1) (finiteCost 1 (code n w).2) s u).toReal
    ∃ δ : ℕ → Ω → ℝ, (∀ n w, 0 ≤ δ n w) ∧
      (∀ n w s u, |scale n * orbitDistance (finiteCofiniteGroup F (tree n w)).val
        (actualFiniteContourLeaf (size n) (tree n w) s) (actualFiniteContourLeaf (size n) (tree n w) u) -
        brownian n w s u| ≤ δ n w) ∧
      ∀ ε > 0, Tendsto (fun n => Q {w | ε < δ n w}) atTop (𝓝 0) := by
  intro scale brownian
  let times (n : ℕ) (w : Ω) := actualFiniteContourLeafTimes (size n) (tree n w)
  let mesh (n : ℕ) (w : Ω) :=
    if (tree n w).val.1.numLeaves = size n then finiteContourLeafMesh (tree n w).val else 1
  have hMesh (n : ℕ) (w : Ω) (s : I) :
      |(s : ℝ) - nearestLeafTime (times n w) s| ≤ mesh n w := by
    by_cases hExact : (tree n w).val.1.numLeaves = size n
    · have h : ∃ j : Fin (size n + 1), |(s : ℝ) - times n w j| ≤
          finiteContourLeafMesh (tree n w).val := by
        dsimp only [times]
        rw [← hExact]
        exact actualFiniteContourLeafTimes_mesh (tree n w) s
      obtain ⟨j, hj⟩ := h
      exact (nearestLeafIndex_min (times n w) s j).trans (by simpa only [mesh, ite_eq_left hExact] using hj)
    · have hs := s.property
      have hu := (nearestLeafTime (times n w) s).property
      rw [show mesh n w = 1 by simp [mesh, hExact], abs_le]
      exact ⟨by linarith only [hs.1, hu.2], by linarith only [hs.2, hu.1]⟩
  have hMeasurableMesh (n : ℕ) : Measurable (mesh n) := by
    have hTreeVal := measurable_subtype_coe.comp (hTree n)
    exact Measurable.ite ((CoefficientRoot.measurableSet_nonrootSize (size n)).preimage hTreeVal)
      (measurable_finiteContourLeafMesh.comp hTreeVal) measurable_const
  have hMeshAE : ∀ᵐ w ∂Q, Tendsto (fun n => mesh n w) atTop (𝓝 0) := by
    filter_upwards [hTreeSize, hHeight] with w hSizeEventually hHt
    have hLeaves : Tendsto (fun n => (tree n w).val.1.numLeaves) atTop atTop :=
      hSize.congr' (hSizeEventually.mono (fun n hn => hn.symm))
    exact (tendsto_finiteContourLeafMesh_of_normalized_height (fun n => (tree n w).val)
      hLeaves (heightLimit w) hHt).congr' (hSizeEventually.mono (fun n hn => by simp [mesh, hn]))
  have hMeasure : TendstoInMeasure Q mesh atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae_of_measurable_edist
      (fun n => (hMeasurableMesh n).edist measurable_const) hMeshAE
  have hSmallMesh (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => Q {w | ε ≤ mesh n w}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hMeasure (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)) (fun _ => bot_le)
    intro n
    apply measure_mono
    intro w hw
    change ε ≤ mesh n w at hw
    change ENNReal.ofReal ε ≤ edist (mesh n w) (0 : ℝ)
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (hε.le.trans hw)]
    exact ENNReal.ofReal_le_ofReal hw
  obtain ⟨err, _, hError, hSmall⟩ :=
    actualFiniteLeafPairProxyError_in_probability Q F size hSize tree hTree code hCode hProxy
  apply actualFiniteContourLeaf_distortion_of_grid_proxy (fun _ => Q) F S size hSize tree
    code hCode hLaw mesh err hMesh hSmallMesh hSmall
  intro n w i j
  exact (le_ciSup (Set.finite_range (leafProxyError F (size n) (tree n w) (code n w))).bddAbove
    (i,j)).trans (hError n w)

end WP.V5.Brownian.BC.WPQStarClassCoupling
