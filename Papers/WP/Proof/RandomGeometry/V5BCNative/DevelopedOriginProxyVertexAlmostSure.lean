import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyVertexLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeightGrid

/-! Retain the same coupled finite source when taking a further
subsequence with summable physical exceptional probabilities. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open scoped unitInterval ENNReal Topology

namespace WP.V5.Brownian.BC

open Common CyclicReroot FirstCut WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw

/-- On one common probability space, the strict finite probabilities
supply an almost sure further subsequence with eventually good
physical angles, branch lengths and exact size. -/
theorem exists_subseq_ae_original_finite_contour_path_good
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, 0 < size n → P.map (tree n) = strictFiniteBCTreeLaw (size n)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ w ∂P, ∀ᶠ n in atTop, OriginalFiniteContourPathGood (size (k n)) (tree (k n) w) := by
  let Bad (i : ℕ) : Set Ω := {w | ¬OriginalFiniteContourPathGood (size i) (tree i w)}
  have hP : Tendsto (fun i => P (Bad i)) atTop (𝓝 0) :=
    original_finite_contour_path_good_in_probability (fun _ => P) size hSizes tree hTree hLaw
  let r (i : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞)^i
  have hR (i : ℕ) : 0 < r i := ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) i
  have hBounds (i : ℕ) : ∃ j : ℕ, ∀ k ≥ j, P (Bad k) < r i :=
    eventually_atTop.1 (hP.eventually (Iio_mem_nhds (hR i)))
  choose N hN using hBounds
  let k : ℕ → ℕ := Nat.rec (N 0) (fun i j => max (N (i+1)) (j+1))
  have hk₀ : StrictMono k := strictMono_nat_of_lt_succ fun i =>
    show k i < max (N (i+1)) (k i+1) from (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hk₁ (i : ℕ) : N i ≤ k i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact le_max_left _ _
  have hSeries : (∑' i, r i) ≠ ∞ := by
    dsimp only [r]
    rw [ENNReal.tsum_geometric_two]
    simp
  have hSummable : (∑' i, P (Bad (k i))) ≠ ∞ :=
    ne_top_of_le_ne_top hSeries (ENNReal.tsum_le_tsum fun i => (hN i (k i) (hk₁ i)).le)
  refine ⟨k,hk₀,?_⟩
  filter_upwards [ae_eventually_notMem (μ:=P) (s:=fun i => Bad (k i)) hSummable] with w hw
  filter_upwards [hw] with n hn
  exact not_not.mp hn

/-- On a fixed coupled sample, eventual occurrence of the actual
physical good events forces the uniform repeated-vertex metric error
to vanish on the original contour and original size normalization. -/
theorem actual_finite_proxy_same_vertex_eventually_of_path_good
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i j : ℕ,
      ∀ (hi : i ≤ (finiteContourOppositeVisits (tree n).val).length)
        (hj : j ≤ (finiteContourOppositeVisits (tree n).val).length),
      finiteOriginIndexedSpineVertex (tree n) i = finiteOriginIndexedSpineVertex (tree n) j →
      (((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (tree n).val.1.numLeaves (tree n)
          (unitInterval.symm (finiteOriginIndexedSpineTime (tree n) i hi))
          (unitInterval.symm (finiteOriginIndexedSpineTime (tree n) j hj)) ≤ ε := by
  let N (n : ℕ) := (tree n).val.1.numLeaves
  let s (n : ℕ) := ((N n:ℝ)+1)^(-(1/4:ℝ))
  let A (n : ℕ) := 2*Real.log (Real.pi/originalContourAngleCutoff (N n))
  let R (n : ℕ) := (2*(originalContourBranchCutoff (N n):ℝ)+6)*A n+1
  have hError : Tendsto (fun n => 2*(s n*R n)) atTop (𝓝 0) := by
    simpa only [s,R,A,mul_zero,Function.comp_def,N] using
      (original_contour_clipped_path_error_tendsto.const_mul (2:ℝ)).comp hSize
  filter_upwards [hGood,hError.eventually (Iio_mem_nhds hε)] with n hG hE
  intro i j hi hj hSame
  let t := tree n
  obtain ⟨hN,_,hAngle,hBranch⟩ := hG
  let H := maxExtremeBranchLength (decode t.val.1 t.val.2)
  have hAngles := actual_vertexAngles_ge_of_not_small (originalContourAngleCutoff (N n)) t.val hAngle
  have hm := actualFiniteContourProxyDistance_same_vertex_le F t hN (originalContourAngleCutoff (N n))
    (originalContourAngleCutoff_pos (N n)) hAngles (finiteOriginIndexedSpineTime t i hi)
    (finiteOriginIndexedSpineTime t j hj) i j hi hj
    (finiteOriginIndexedSpineTime_mul t i hi) (finiteOriginIndexedSpineTime_mul t j hj) hSame
  have hH : (H:ℝ) ≤ originalContourBranchCutoff (N n) := Nat.cast_le.mpr (lt_of_not_ge hBranch).le
  have hA : 0 ≤ A n := mul_nonneg (by norm_num) (original_contour_angle_cutoff_log_nonneg (N n))
  have hK : 2*(H:ℝ)+4 ≤ 2*(originalContourBranchCutoff (N n):ℝ)+6 := by linarith only [hH]
  have hRec : 2*((2*(H:ℝ)+4)*A n+1) ≤ 2*R n := by
    have h := mul_le_mul_of_nonneg_right hK hA
    dsimp only [R]
    linarith only [h]
  have hS : 0 ≤ s n := by dsimp only [s,N]; positivity
  have h := mul_le_mul_of_nonneg_left (hm.trans hRec) hS
  have hSmall : 2*(s n*R n) < ε := hE
  exact h.trans (by linarith only [hSmall])

end WP.V5.Brownian.BC
