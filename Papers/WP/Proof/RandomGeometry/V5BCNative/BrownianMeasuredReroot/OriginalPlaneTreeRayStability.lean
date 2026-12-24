import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCanonicalLaw
import Batteries.Tactic.OpenPrivate

/-! First hitting times need not be continuous. Their points in the limit
metric are uniformly stable, including levels beyond the perturbed minimum. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open private infOn from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes
open private least_time level from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstDescent

private abbrev Path := C(I, ℝ)

private theorem ray_level (z : Path) {r : ℝ} (hr : 0 ≤ r) :
    z (ray z r) = level z r := by
  have h₀ : -pathNegativeMinimum z ≤ z 0 := by
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn univ_nonempty z.continuous.continuousOn
    rw [pathNegativeMinimum_at z t (fun u => ht (mem_univ u)), neg_neg]
    exact ht (mem_univ _)
  have ht : z (ray z r) ≤ level z r := (least_time z r).choose_spec.1
  have hh : level z r ≤ z 0 := max_le (sub_le_self _ hr) h₀
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' (show (0 : I) ≤ ray z r from unitInterval.nonneg')
    z.continuous.continuousOn (show level z r ∈ Icc (z (ray z r)) (z 0) from ⟨ht, hh⟩)
  have he : ray z r ≤ u := (least_time z r).choose_spec.2 hu'.le
  rwa [le_antisymm he hu.2]

private theorem ray_prefix (z : Path) {r : ℝ} (hr : 0 ≤ r) {s : I} (hs : s ≤ ray z r) :
    level z r ≤ z s := by
  rcases lt_or_eq_of_le hs with h | rfl
  · exact le_of_not_ge fun he => h.not_ge ((least_time z r).choose_spec.2 he)
  exact (ray_level z hr).ge

private theorem level_bound {z w : Path} (r : ℝ) {δ : ℝ} (hd : dist z w ≤ δ) :
    level z r ≤ level w r + δ := by
  have h₀ := (ContinuousMap.dist_apply_le_dist (f := z) (g := w) 0).trans hd
  rw [Real.dist_eq] at h₀
  have hm := pathNegativeMinimum_lipschitz.dist_le_mul z w
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at hm
  unfold level
  refine max_le ?_ ?_
  · exact le_trans (show z 0 - r ≤ (w 0 - r) + δ by linarith [(abs_le.mp h₀).2])
      (add_le_add_left (le_max_left _ _) _)
  exact le_trans (show -pathNegativeMinimum z ≤ -pathNegativeMinimum w + δ by
    linarith only [(abs_le.mp (hm.trans hd)).1]) (add_le_add_left (le_max_right _ _) _)

theorem ray_stability {q : Observation} (hq : MetricBounds q.1)
    {w : Path} {r δ : ℝ} (hr : 0 ≤ r) (hd : dist q.1.1.2 w ≤ δ) :
    q.1.2 (ray q.1.1.2 r, ray w r) ≤ 6 * δ := by
  let z := q.1.1.2
  have hδ := dist_nonneg.trans hd
  have hs (s : I) : |z s - w s| ≤ δ :=
    (Real.dist_eq _ _).ge.trans ((ContinuousMap.dist_apply_le_dist s).trans hd)
  have he (s : I) : extend z s = z s :=
    congrArg (fun f : Path => f s) (restrict_extend z)
  have hi : level z r - 2 * δ ≤ infOn (extend z)
      (uIcc (ray z r).val (ray w r).val) := by
    refine le_csInf (nonempty_uIcc.image _) ?_
    rintro _ ⟨s, hu, rfl⟩
    have hs₀ : 0 ≤ s := (le_min (ray z r).property.1 (ray w r).property.1).trans hu.1
    have hs₁ : s ≤ 1 := hu.2.trans (max_le (ray z r).property.2 (ray w r).property.2)
    let t : I := ⟨s, hs₀, hs₁⟩
    change level z r - 2 * δ ≤ extend z t
    rw [he]
    rcases le_max_iff.mp hu.2 with h | h
    · linarith only [ray_prefix z hr (show t ≤ ray z r from h), hδ]
    linarith only [ray_prefix w hr (show t ≤ ray w r from h),
      level_bound r (show dist z w ≤ δ from hd), (abs_le.mp (hs t)).1]
  apply (hq.2.2.2.2 _ _).trans
  change circleLabelCost 1 (extend z) (ray z r) (ray w r) ≤ 6 * δ
  unfold circleLabelCost
  rw [he, he, ray_level z hr]
  have hm := le_max_of_le_left (c := infOn (extend z)
    (Icc 0 (min (ray z r).val (ray w r).val) ∪ Icc (max (ray z r).val (ray w r).val) 1)) hi
  have hh : dist w z ≤ δ := (dist_comm _ _).trans_le hd
  linarith only [hm, (abs_le.mp (hs (ray w r))).2, ray_level w hr, level_bound r hh]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
