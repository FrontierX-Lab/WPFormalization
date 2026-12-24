import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkEvaluation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarVervaatPathLaw

/-! The active-edge covariance is within three height steps of the
continuous covariance at each pair of physical observation times. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open Set OddBridge WP.V5.Brownian.TangentCoding
open scoped unitInterval

def segmentMin (s t : I) (x : C(I, ℝ)) : ℝ := sInf (x '' uIcc s t)

theorem segmentMin_min (s t : I) (x : C(I, ℝ)) :
    ∃ u ∈ uIcc s t, segmentMin s t x = x u ∧ ∀ v ∈ uIcc s t, x u ≤ x v := by
  obtain ⟨u, hu, h⟩ := isCompact_uIcc.exists_isMinOn
    (⟨s, left_mem_uIcc⟩ : (uIcc s t).Nonempty) x.continuous.continuousOn
  refine ⟨u, hu, ?_, fun _ hv => h hv⟩
  exact IsLeast.csInf_eq ⟨⟨u, hu, rfl⟩, fun _ ⟨_, hv, he⟩ => he ▸ h hv⟩

theorem segmentMin_lipschitz (s t : I) : LipschitzWith 1 (segmentMin s t) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  obtain ⟨x, hx, he, h⟩ := segmentMin_min s t f
  obtain ⟨y, hy, he', h'⟩ := segmentMin_min s t g
  have h₁ : dist (f x) (g x) ≤ dist f g := ContinuousMap.dist_apply_le_dist x
  have h₂ : dist (f y) (g y) ≤ dist f g := ContinuousMap.dist_apply_le_dist y
  rw [he, he', NNReal.coe_one, one_mul, Real.dist_eq]
  rw [Real.dist_eq] at h₁ h₂
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1, h' x hx],
    by linarith [(abs_le.mp h₂).2, h y hy]⟩

theorem segmentMin_original (s t : I) (e : C(ℝ, ℝ)) :
    segmentMin s t (originalNormalizedRadialUnitPath e) =
      finiteLifetimeCovariance e (s : ℝ) (t : ℝ) := by
  change sInf _ = sInf (e '' uIcc (s : ℝ) t)
  apply congrArg sInf
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.val, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, uIcc_subset_Icc s.property t.property hu⟩, hu, rfl⟩

variable {m : ℕ}

def overlap (q : PlaneShape m) (s t : I) : ℝ :=
  OddBridge.ratio m * ∑ r, coeffs q (slot m s) r * coeffs q (slot m t) r

private theorem overlap_ordered (hm : 0 < m) (q : PlaneShape m) (s t : I) (hst : s ≤ t) :
    |overlap q s t - segmentMin s t (centeredShapePath q)| ≤ 3 * OddBridge.ratio m := by
  let i := slot m s
  let j := slot m t
  have hij : i ≤ j := slot_mono m hst
  let H (r : Fin (2 * m + 1)) := planeDyckPrefixHeight q.val r.val
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image (Finset.Icc i j) H
    ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
  obtain ⟨hil, hlj⟩ := Finset.mem_Icc.mp hl
  have he := coeffs_cov hm q i j l hil hlj
    (fun k hk hk' => hmin k (Finset.mem_Icc.mpr ⟨hk, hk'⟩))
  obtain ⟨u, hu, hex, hxu⟩ := segmentMin_min s t (centeredShapePath q)
  rw [uIcc_of_le hst] at hu hxu
  obtain ⟨v, hv, hev⟩ := slot_attained hm s t l hil hlj hst
  have hL : H l ≤ H (slot m u) :=
    hmin _ (Finset.mem_Icc.mpr ⟨slot_mono m hu.1, slot_mono m hu.2⟩)
  have h₁ := (abs_le.mp (height_floor_error q v)).2
  rw [hev] at h₁
  have h₂ := (abs_le.mp (height_floor_error q u)).1
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hL) (ratio_pos m).le
  unfold H at h₃
  rw [overlap, show (∑ r, coeffs q (slot m s) r * coeffs q (slot m t) r) = _ from he, hex]
  exact abs_le.mpr ⟨by linarith only [h₁, hxu v hv], by linarith only [h₂, h₃]⟩

theorem overlap_error (hm : 0 < m) (q : PlaneShape m) (s t : I) :
    |overlap q s t - segmentMin s t (centeredShapePath q)| ≤ 3 * OddBridge.ratio m := by
  rcases le_total s t with h | h
  · exact overlap_ordered hm q s t h
  have ho : overlap q s t = overlap q t s := by
    unfold overlap
    simp_rw [mul_comm (coeffs q (slot m s) _)]
  have he : segmentMin s t = segmentMin t s := by unfold segmentMin; rw [uIcc_comm]
  rw [he, ho]
  exact overlap_ordered hm q t s h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
