import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCuspRankMatrix
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCuspRankUniform

/-! Along a common original ordinary contour and proxy limit, exact
uniform finite cusp ranks have the two marked limits in BC Proposition 43. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling

private theorem eventually_fullRank_eq_retained
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (u : I) (hu : u < (1:I)) :
    ∀ᶠ n in atTop, originalFullCuspRank (size n) u =
      (originalRetainedCuspRank (size n) u).castSucc := by
  filter_upwards [eventually_originalFullCuspRank_retained size hSize u hu] with n hn
  apply Fin.ext
  exact (Nat.min_eq_left (Nat.le_of_lt_succ hn)).symm

/-- Two original uniform ranks converge, on the actual same trees and
same ordinary contour, to the limiting distance between their chosen times. -/
theorem actual_finite_cusp_pair_tendsto_original_proxy
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (C : C(I,ℝ))
    (hHeight : Tendsto (fun n => finiteNormalizedContourHeight (tree n).val) atTop (𝓝 C))
    (D : C(I×I,ℝ))
    (hProxy : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (tree n).val.1.numLeaves (tree n) s t-D (s,t)| < ε)
    (u v : I) (hu : u < (1:I)) (hv : v < (1:I)) :
    let N (n : ℕ) := (tree n).val.1.numLeaves
    Tendsto (fun n => ((N n:ℝ)+1)^(-(1/4:ℝ)) * actualFiniteCuspRankMatrix F (N n) (tree n)
        (originalFullCuspRank (N n) u) (originalFullCuspRank (N n) v)) atTop (𝓝 (D (u,v))) := by
  intro N
  let T (n : ℕ) (s : I) := actualFiniteContourLeafTimes (N n) (tree n)
    (originalRetainedCuspRank (N n) s)
  have hU : Tendsto (fun n => T n u) atTop (𝓝 u) :=
    actual_original_cusp_rank_time_tendsto tree hSize C hHeight u hu
  have hV : Tendsto (fun n => T n v) atTop (𝓝 v) :=
    actual_original_cusp_rank_time_tendsto tree hSize C hHeight v hv
  have hD : Tendsto (fun n => D (T n u,T n v)) atTop (𝓝 (D (u,v))) :=
    (D.continuous.tendsto (u,v)).comp (hU.prodMk_nhds hV)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := half_pos hε
  filter_upwards [eventually_fullRank_eq_retained N hSize u hu, eventually_fullRank_eq_retained N hSize v hv,
    hProxy (ε/2) hh, Metric.tendsto_nhds.mp hD (ε/2) hh] with n hR hS hP hD'
  rw [hR,hS,actualFiniteCuspRankMatrix_castSucc_castSucc,Real.dist_eq]
  have hi := hP (T n u) (T n v)
  have hj : |D (T n u,T n v)-D (u,v)| < ε/2 := by simpa only [Real.dist_eq] using hD'
  exact (abs_sub_le _ (D (T n u,T n v)) _).trans_lt (by linarith only [hi,hj])

/-- The actual distinguished cusp row tends to the rooted distance
readout at the minimum of the very same limiting label excursion. -/
theorem actual_finite_cusp_origin_tendsto_label_gap
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (C : C(I,ℝ))
    (hHeight : Tendsto (fun n => finiteNormalizedContourHeight (tree n).val) atTop (𝓝 C))
    (Z : C(ℝ,ℝ))
    (hLabels : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε)
    (u : I) (hu : u < (1:I)) :
    let N (n : ℕ) := (tree n).val.1.numLeaves
    Tendsto (fun n => ((N n:ℝ)+1)^(-(1/4:ℝ)) * actualFiniteCuspRankMatrix F (N n) (tree n)
        (Fin.last (N n+1)) (originalFullCuspRank (N n) u)) atTop
      (𝓝 ((Z u-Z (originalContourLabelFirstMinimum Z))/2)) := by
  intro N
  let T (n : ℕ) := actualFiniteContourLeafTimes (N n) (tree n)
  let i (n : ℕ) := originalRetainedCuspRank (N n) u
  let m := originalContourLabelFirstMinimum Z
  let a (n : ℕ) := ((N n:ℝ)+1)^(-(1/4:ℝ))
  let L (n : ℕ) := Real.log (finiteOriginPeriod (tree n) (F.realize (tree n)))
  let v (n : ℕ) := actualFiniteContourLeafLabel (tree n) (nearestLeafIndex (T n) m)
  let w (n : ℕ) := actualFiniteContourLeafLabel (tree n) (i n)
  have hM : Tendsto (fun n => a n*(L n+v n/2)) atTop (𝓝 0) :=
    original_finite_origin_near_limiting_label_minimum F tree hSize hGood Z hLabels
  have hV : Tendsto (fun n => a n*v n) atTop (𝓝 (Z m)) :=
    original_scaled_nearest_leaf_label_tendsto tree hSize hGood Z hLabels m
  have hT : Tendsto (fun n => T n (i n)) atTop (𝓝 u) :=
    actual_original_cusp_rank_time_tendsto tree hSize C hHeight u hu
  have hZ : Tendsto (fun n => Z (T n (i n))) atTop (𝓝 (Z u)) :=
    (Z.continuous.tendsto (u:ℝ)).comp (continuous_subtype_val.continuousAt.tendsto.comp hT)
  have hW : Tendsto (fun n => a n*w n) atTop (𝓝 (Z u)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh := half_pos hε
    filter_upwards [hLabels (ε/2) hh, Metric.tendsto_nhds.mp hZ (ε/2) hh] with n hL hZn
    have hQ := hL (T n (i n))
    change |a n*actualOrdinaryContourLabelValue (tree n) (T n (i n))-Z (T n (i n))| < ε/2 at hQ
    rw [show actualOrdinaryContourLabelValue (tree n) (T n (i n)) = w n from
      actualOppositeContourLabelValue_at_leaf (tree n) (i n)] at hQ
    have hj : |Z (T n (i n))-Z u| < ε/2 := by simpa only [Real.dist_eq] using hZn
    change |a n*w n-Z u| < ε
    exact (abs_sub_le _ (Z (T n (i n))) _).trans_lt (by linarith only [hQ,hj])
  have h := hM.add ((hW.sub hV).div_const 2)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_fullRank_eq_retained N hSize u hu] with n hn
  rw [hn,actualFiniteCuspRankMatrix_last_castSucc]
  change a n*(L n+v n/2)+(a n*w n-a n*v n)/2 = a n*(L n+w n/2)
  ring

end WP.V5.Brownian.BC
