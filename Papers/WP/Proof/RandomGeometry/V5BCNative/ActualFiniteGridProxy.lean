import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereContourModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLeafMesh

/-! The original finite horocycle proxy at labelled leaf visits determines the
all-time comparison on the same Brownian code. The mesh error is controlled by
the modulus of the limiting labels. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal unitInterval UpperHalfPlane

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.MeasuredReroot WP.V5.Task2.CriticalMoving.Joint

/-- The literal set-distance proxy uses the same two physical horocycles after
rounding the arguments to their selected leaf visits. -/
theorem actualFiniteContourProxyDistance_nearestLeafTime
    (F : ClassicalFiniteGeometrySource) (n : ℕ) (t : StrictFiniteTree 0) (s u : I) :
    actualFiniteContourProxyDistance F n t
      (nearestLeafTime (actualFiniteContourLeafTimes n t) s)
      (nearestLeafTime (actualFiniteContourLeafTimes n t) u) =
      actualFiniteContourProxyDistance F n t s u := by
  unfold actualFiniteContourProxyDistance actualFiniteContourHorocycle
  simp only [nearestLeafIndex_nearestLeafTime]

private def scaledContourModulusSet (code : LifetimeLabelPaths) (mesh : ℝ) : Set ℝ :=
  {d | ∃ s u : I, |(s : ℝ) - u| ≤ mesh ∧
    d = cWP * dist (unitContourProjection code s) (unitContourProjection code u)}

private theorem scaledContourModulusSet_nonempty (code : LifetimeLabelPaths) {mesh : ℝ}
    (hMesh : 0 ≤ mesh) : (scaledContourModulusSet code mesh).Nonempty :=
  ⟨0, 0, 0, by simpa only [sub_self, abs_zero] using hMesh, by simp⟩

private theorem scaledContourModulusSet_bddAbove (code : LifetimeLabelPaths) (mesh : ℝ) :
    BddAbove (scaledContourModulusSet code mesh) := by
  let carrier := range (unitContourProjection code)
  have hBound : Bornology.IsBounded carrier := (isCompact_range (continuous_unitContourProjection code)).isBounded
  refine ⟨cWP * diam carrier, ?_⟩
  rintro d ⟨s, u, _, rfl⟩
  exact mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem hBound (mem_range_self s) (mem_range_self u)) actual_cWP_pos.le

private theorem scaled_contour_modulus_small
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (Q : ∀ n, Measure (Ω n))
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hLaw : ∀ n, (Q n).map (code n) = S.toMeasure)
    (mesh : ∀ n, Ω n → ℝ) (hNonnegative : ∀ n w, 0 ≤ mesh n w)
    (hSmall : ∀ a > 0, Tendsto (fun n => Q n {w | a ≤ mesh n w}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => Q n
      {w | ε < sSup (scaledContourModulusSet (code n w) (mesh n w))}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le bot_le, ?_⟩
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  let q := ε / (3 * cWP)
  have hq : 0 < q := div_pos hε (by positivity [actual_cWP_pos])
  obtain ⟨r, hr, hEvent⟩ := small_label_oscillation_event S.toMeasure q hq b hb
  have hFactor : cWP * (3 * q) = ε := by dsimp only [q]; field_simp [actual_cWP_pos.ne']
  have hTail := (hSmall r hr).add (tendsto_const_nhds (x := S.toMeasure (labelOscillationEvent q r)))
  rw [zero_add] at hTail
  filter_upwards [hTail.eventually (Iio_mem_nhds (hEvent.trans_lt hba))] with n hn
  have hSubset : {w | ε < sSup (scaledContourModulusSet (code n w) (mesh n w))} ⊆
      {w | r ≤ mesh n w} ∪ (code n) ⁻¹' labelOscillationEvent q r := by
    intro w hw
    by_contra hOutside
    have hOutside' := not_or.mp hOutside
    have hmesh : mesh n w < r := lt_of_not_ge hOutside'.1
    have hSup : sSup (scaledContourModulusSet (code n w) (mesh n w)) ≤ ε := by
      apply csSup_le (scaledContourModulusSet_nonempty _ (hNonnegative n w))
      rintro d ⟨s, u, hsu, rfl⟩
      calc
        _ ≤ cWP * (3 * q) := mul_le_mul_of_nonneg_left
          (sphere_contour_dist_le_of_small_label_oscillation (code n w) q r hOutside'.2
            s u (hsu.trans_lt hmesh)) actual_cWP_pos.le
        _ = ε := hFactor
    exact (not_lt_of_ge hSup) hw
  refine ((measure_mono hSubset).trans (measure_union_le _ _)).trans_lt ?_
  rwa [← Measure.map_apply (hCode n) (isOpen_labelOscillationEvent q r).measurableSet, hLaw n]

/-- The actual finite comparison at pairs of labelled leaf visits and the
original mesh estimate supply the whole contour distortion field in (Y.13).
The two distances use the same coupled Brownian code and actual finite WP tree. -/
theorem actualFiniteContourLeaf_distortion_of_grid_proxy
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (Q : ∀ n, Measure (Ω n))
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hLaw : ∀ n, (Q n).map (code n) = S.toMeasure)
    (mesh err : ∀ n, Ω n → ℝ)
    (hMesh : ∀ n w (s : I), |(s : ℝ) - nearestLeafTime (actualFiniteContourLeafTimes (size n) (tree n w)) s|
      ≤ mesh n w)
    (hSmallMesh : ∀ ε > 0, Tendsto (fun n => Q n {w | ε ≤ mesh n w}) atTop (𝓝 0))
    (hSmallError : ∀ ε > 0, Tendsto (fun n => Q n {w | ε < err n w}) atTop (𝓝 0)) :
    let scale (n : ℕ) := ((size n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
    let times (n : ℕ) (w : Ω n) := actualFiniteContourLeafTimes (size n) (tree n w)
    let brownian (n : ℕ) (w : Ω n) (s u : I) :=
      cWP * (chainEDistance (finiteTreeSame 1 (code n w).1) (finiteCost 1 (code n w).2) s u).toReal
    (∀ n w i j, |scale n * actualFiniteContourProxyDistance F (size n) (tree n w)
      (times n w i) (times n w j) - brownian n w (times n w i) (times n w j)| ≤ err n w) →
    ∃ δ : ∀ n, Ω n → ℝ, (∀ n w, 0 ≤ δ n w) ∧
      (∀ n w s u, |scale n * orbitDistance (finiteCofiniteGroup F (tree n w)).val
        (actualFiniteContourLeaf (size n) (tree n w) s) (actualFiniteContourLeaf (size n) (tree n w) u) -
        brownian n w s u| ≤ δ n w) ∧
      ∀ ε > 0, Tendsto (fun n => Q n {w | ε < δ n w}) atTop (𝓝 0) := by
  intro scale times brownian hGrid
  have hNonnegative n w : 0 ≤ mesh n w := (abs_nonneg _).trans (hMesh n w 0)
  let modulus (n : ℕ) (w : Ω n) := sSup (scaledContourModulusSet (code n w) (mesh n w))
  let δ (n : ℕ) (w : Ω n) := err n w + 2 * (scale n) + 2 * modulus n w
  have hScale (n : ℕ) : 0 ≤ scale n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro n w
    have he : 0 ≤ err n w := (abs_nonneg _).trans (hGrid n w 0 0)
    have hm : 0 ≤ modulus n w := le_csSup (scaledContourModulusSet_bddAbove _ _)
      ⟨0, 0, by simpa only [sub_self, abs_zero] using hNonnegative n w, by simp⟩
    dsimp only [δ]
    linarith only [he, hScale n, hm]
  · intro n w s u
    let foot := nearestLeafTime (times n w)
    have hApprox (v : I) :
        cWP * dist (unitContourProjection (code n w) v) (unitContourProjection (code n w) (foot v)) ≤
          modulus n w :=
      le_csSup (scaledContourModulusSet_bddAbove _ _) ⟨v, foot v, hMesh n w v, rfl⟩
    have hBrownian : |brownian n w (foot s) (foot u) - brownian n w s u| ≤ 2 * modulus n w := by
      change |cWP * dist (unitContourProjection (code n w) (foot s)) (unitContourProjection (code n w) (foot u)) -
        cWP * dist (unitContourProjection (code n w) s) (unitContourProjection (code n w) u)| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg actual_cWP_pos.le, ← Real.dist_eq]
      have h := mul_le_mul_of_nonneg_left (dist_dist_dist_le
        (unitContourProjection (code n w) (foot s)) (unitContourProjection (code n w) (foot u))
        (unitContourProjection (code n w) s) (unitContourProjection (code n w) u)) actual_cWP_pos.le
      rw [mul_add,
        dist_comm (unitContourProjection (code n w) (foot s)) (unitContourProjection (code n w) s),
        dist_comm (unitContourProjection (code n w) (foot u)) (unitContourProjection (code n w) u)] at h
      linarith only [h, hApprox s, hApprox u]
    let ordinary := orbitDistance (finiteCofiniteGroup F (tree n w)).val
      (actualFiniteContourLeaf (size n) (tree n w) s) (actualFiniteContourLeaf (size n) (tree n w) u)
    let proxy := actualFiniteContourProxyDistance F (size n) (tree n w) s u
    have hProxy : |scale n * ordinary - scale n * proxy| ≤ 2 * scale n := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hScale n), mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (actualFiniteContourProxyDistance_error F (size n) (tree n w) s u)
        (hScale n)
    have hFinite := hGrid n w (nearestLeafIndex (times n w) s) (nearestLeafIndex (times n w) u)
    change |scale n * actualFiniteContourProxyDistance F (size n) (tree n w) (foot s) (foot u) -
      brownian n w (foot s) (foot u)| ≤ err n w at hFinite
    rw [actualFiniteContourProxyDistance_nearestLeafTime] at hFinite
    change |scale n * ordinary - brownian n w s u| ≤ δ n w
    refine (abs_sub_le _ (scale n * proxy) _).trans ?_
    have hSecond := abs_sub_le (scale n * proxy) (brownian n w (foot s) (foot u)) (brownian n w s u)
    dsimp only [δ]
    linarith only [hProxy, hSecond, hFinite, hBrownian]
  · intro ε hε
    have hMod := scaled_contour_modulus_small Q S code hCode hLaw mesh hNonnegative hSmallMesh
      (ε / 6) (by positivity)
    have hErr := hSmallError (ε / 3) (by positivity)
    have hS : Tendsto scale atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
        (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hSize))
    have hTwo : Tendsto (fun n => 2 * scale n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hS.const_mul (2 : ℝ)
    have hSum : Tendsto (fun n => Q n {w | ε / 3 < err n w} + Q n {w | ε / 6 < modulus n w})
        atTop (𝓝 0) := by simpa only [add_zero] using hErr.add hMod
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hTwo.eventually (Iio_mem_nhds (show 0 < ε / 3 by positivity))] with n hn
    refine (measure_mono (t := {w | ε / 3 < err n w} ∪ {w | ε / 6 < modulus n w}) ?_).trans
      (measure_union_le _ _)
    intro w hw
    by_contra hOutside
    have he : err n w ≤ ε / 3 := le_of_not_gt (not_or.mp hOutside).1
    have hm : modulus n w ≤ ε / 6 := le_of_not_gt (not_or.mp hOutside).2
    change ε < err n w + 2 * scale n + 2 * modulus n w at hw
    change 2 * scale n < ε / 3 at hn
    linarith only [hw, hn, he, hm]

/-- Use the original normalized height on the same Skorokhod coupling to
supply the finite physical time mesh. The source tree law fixes the leaf
count almost surely, and every representative remains defined on all samples. -/
theorem actualFiniteContourLeaf_distortion_of_grid_proxy_and_height
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (tree : ∀ n, Ω → StrictFiniteTree 0)
    (code : ∀ n, Ω → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hLaw : ∀ n, Q.map (code n) = S.toMeasure)
    (hTree : ∀ n, Measurable (tree n))
    (hTreeSize : ∀ᵐ w ∂Q, ∀ n, (tree n w).val.1.numLeaves = size n)
    (heightLimit : Ω → C(I, ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val)
      atTop (𝓝 (heightLimit w)))
    (err : ℕ → Ω → ℝ)
    (hSmallError : ∀ ε > 0, Tendsto (fun n => Q {w | ε < err n w}) atTop (𝓝 0)) :
    let scale (n : ℕ) := ((size n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
    let times (n : ℕ) (w : Ω) := actualFiniteContourLeafTimes (size n) (tree n w)
    let brownian (n : ℕ) (w : Ω) (s u : I) :=
      cWP * (chainEDistance (finiteTreeSame 1 (code n w).1) (finiteCost 1 (code n w).2) s u).toReal
    (∀ n w i j, |scale n * actualFiniteContourProxyDistance F (size n) (tree n w)
      (times n w i) (times n w j) - brownian n w (times n w i) (times n w j)| ≤ err n w) →
    ∃ δ : ∀ n, Ω → ℝ, (∀ n w, 0 ≤ δ n w) ∧
      (∀ n w s u, |scale n * orbitDistance (finiteCofiniteGroup F (tree n w)).val
        (actualFiniteContourLeaf (size n) (tree n w) s) (actualFiniteContourLeaf (size n) (tree n w) u) -
        brownian n w s u| ≤ δ n w) ∧
      ∀ ε > 0, Tendsto (fun n => Q {w | ε < δ n w}) atTop (𝓝 0) := by
  intro scale times brownian hGrid
  let mesh (n : ℕ) (w : Ω) :=
    if (tree n w).val.1.numLeaves = size n then finiteContourLeafMesh (tree n w).val else 1
  have hMesh (n : ℕ) (w : Ω) (s : I) :
      |(s : ℝ) - nearestLeafTime (times n w) s| ≤ mesh n w := by
    by_cases hExact : (tree n w).val.1.numLeaves = size n
    · have hi' : ∃ j : Fin (size n + 1),
          |(s : ℝ) - times n w j| ≤ finiteContourLeafMesh (tree n w).val := by
        dsimp only [times]
        rw [← hExact]
        exact actualFiniteContourLeafTimes_mesh (tree n w) s
      obtain ⟨j, hj⟩ := hi'
      exact (nearestLeafIndex_min (times n w) s j).trans (by simpa only [mesh, ite_eq_left hExact] using hj)
    · have hs := s.property
      have hu := (nearestLeafTime (times n w) s).property
      rw [show mesh n w = 1 by simp [mesh, hExact], abs_le]
      exact ⟨by linarith only [hs.1, hu.2], by linarith only [hs.2, hu.1]⟩
  have hLeaves : ∀ᵐ w ∂Q, Tendsto (fun n => (tree n w).val.1.numLeaves) atTop atTop :=
    hTreeSize.mono fun w hw => hSize.congr fun n => (hw n).symm
  have hMeshLimit (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => Q {w | ε ≤ mesh n w}) atTop (𝓝 0) := by
    apply (tendsto_finiteContourLeafMesh_measure_of_normalized_height Q
      (fun n w => (tree n w).val) (fun n => measurable_subtype_coe.comp (hTree n))
      heightLimit hLeaves hHeight ε hε).congr
    intro n
    apply measure_congr
    filter_upwards [hTreeSize] with w hw
    simp only [mesh, ite_eq_left (hw n)]
  exact actualFiniteContourLeaf_distortion_of_grid_proxy (fun _ => Q) F S size hSize
    tree code hCode hLaw mesh err hMesh hMeshLimit hSmallError hGrid

end WP.V5.Brownian.BC.WPQStarClassCoupling
