import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyVertexIdentification
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginUniformLeafNetLaw

/-! The finite metric error of all exact repeated vertices vanishes on the
same strict finite source and original quarter-power normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open Set MeasureTheory Filter
open scoped unitInterval ENNReal Topology

namespace WP.V5.Brownian.BC

open Common CyclicReroot FirstCut WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw

/-- Uniformly over all pairs of actual visits of the identical physical
vertex, the scaled finite proxy is negligible under the true strict
finite WP law. This is the metric implication used in BC Proposition 42. -/
theorem actual_finite_proxy_same_vertex_negligible
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n)) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P n {w |
      let t := tree n w
      let D := (finiteContourOppositeVisits t.val).length
      ∃ (s u : I) (i j : ℕ),
        i ≤ D ∧ j ≤ D ∧ (D:ℝ)*(s:ℝ) = i ∧ (D:ℝ)*(u:ℝ) = j ∧
        finiteOriginIndexedSpineVertex t i = finiteOriginIndexedSpineVertex t j ∧
        ε < (((size n+1:ℕ):ℝ)^(-(1/4:ℝ))) *
          actualFiniteContourProxyDistance F (size n) t (unitInterval.symm s) (unitInterval.symm u)}) atTop (𝓝 0) := by
  intro ε hε
  let s (n : ℕ) := ((size n+1:ℕ):ℝ)^(-(1/4:ℝ))
  let A (n : ℕ) := 2*Real.log (Real.pi/originalContourAngleCutoff (size n))
  let R (n : ℕ) := (2*(originalContourBranchCutoff (size n):ℝ)+6)*A n+1
  have hError : Tendsto (fun n => 2*(s n*R n)) atTop (𝓝 0) := by
    simpa only [s,R,A,Nat.cast_add,Nat.cast_one,mul_zero,Function.comp_def] using
      (original_contour_clipped_path_error_tendsto.const_mul (2:ℝ)).comp hSizes
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (original_finite_contour_path_good_in_probability P size hSizes tree hTree hLaw)
    (Filter.Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [hError.eventually (Iio_mem_nhds hε)] with n hn
  apply measure_mono
  intro w hw
  change ¬OriginalFiniteContourPathGood (size n) (tree n w)
  intro hg
  let t := tree n w
  obtain ⟨hn₀,hs,hAngle,hBranch⟩ := hg
  have hN : 2 ≤ t.val.1.numLeaves := by change t.val.1.numLeaves = size n at hs; rwa [hs]
  obtain ⟨u,v,i,j,hi,hj,hI,hJ,hSame,hTooBig⟩ := hw
  have hAngles := actual_vertexAngles_ge_of_not_small (originalContourAngleCutoff (size n)) t.val hAngle
  have hm := actualFiniteContourProxyDistance_same_vertex_le F t hN (originalContourAngleCutoff (size n))
    (originalContourAngleCutoff_pos (size n)) hAngles u v i j hi hj hI hJ hSame
  let H := maxExtremeBranchLength (decode t.val.1 t.val.2)
  have hh : (H:ℝ) ≤ originalContourBranchCutoff (size n) := Nat.cast_le.mpr (lt_of_not_ge hBranch).le
  have hA : 0 ≤ A n := mul_nonneg (by norm_num) (original_contour_angle_cutoff_log_nonneg (size n))
  have hK : 2*(H:ℝ)+4 ≤ 2*(originalContourBranchCutoff (size n):ℝ)+6 := by linarith only [hh]
  have hR : 2*((2*(H:ℝ)+4)*A n+1) ≤ 2*R n := by
    have hd := mul_le_mul_of_nonneg_right hK hA
    dsimp only [R]
    linarith only [hd]
  change actualFiniteContourProxyDistance F t.val.1.numLeaves t (unitInterval.symm u) (unitInterval.symm v) ≤
    2*((2*(H:ℝ)+4)*A n+1) at hm
  change t.val.1.numLeaves = size n at hs
  rw [hs] at hm
  have hS : 0 ≤ s n := by dsimp only [s]; positivity
  have hBound := mul_le_mul_of_nonneg_left (hm.trans hR) hS
  change ε < s n * actualFiniteContourProxyDistance F (size n) t (unitInterval.symm u) (unitInterval.symm v) at hTooBig
  have hSmall : 2*(s n*R n) < ε := hn
  linarith only [hBound,hTooBig,hSmall]

end WP.V5.Brownian.BC
