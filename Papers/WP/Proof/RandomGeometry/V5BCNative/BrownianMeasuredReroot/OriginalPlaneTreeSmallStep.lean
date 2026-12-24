import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSameCorner

/-! Changes of corner for a single tree vertex have uniformly small cost in
the limiting Brownian quotient, including at arbitrary times inside slots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open OddBridge

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (e z : C(ℝ, ℝ))
local notation "L" => FiniteLabelledContour.contour (originalPlaneLabelledTreeContour hm q)
local notation "P" => finiteCodeProjection 1 e z

def vertex (s : I) := (L).corner (slot m s).val

private theorem overlap_same (s t : I) (h : vertex hm q s = vertex hm q t) :
    overlap q.1 s t = OddBridge.ratio m * planeDyckPrefixHeight q.1.val (slot m s).val := by
  have he : coeffs q.1 (slot m s) = coeffs q.1 (slot m t) :=
    funext (same_corner_coeffs hm q.1 q.2 (slot m s) (slot m t) h)
  have hc := coeffs_cov hm q.1 (slot m s) (slot m s) (slot m s) le_rfl le_rfl (by
    intro k hk hk'
    rw [le_antisymm hk' hk])
  unfold overlap
  rw [← he, hc]

def sameStepError (q : PlaneShape m) (e : C(ℝ, ℝ)) : ℝ :=
  4 * dist (centeredShapePath q) (originalNormalizedRadialUnitPath e) + 12 * OddBridge.ratio m

theorem same_step_error (s t : I) (h : vertex hm q s = vertex hm q t) :
    |e s + e t - 2 * finiteLifetimeCovariance e s t| ≤ sameStepError q.1 e := by
  let x := centeredShapePath q.1
  let y := originalNormalizedRadialUnitPath e
  let D := dist x y
  have hgap (w : I) : |x w - e w| ≤ D := by
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (f := x) (g := y) w
  have h₁ := height_floor_error q.1 s
  have h₂ := height_floor_error q.1 t
  have hs := overlap_same hm q s t h
  have ht := overlap_same hm q t s h.symm
  have ho : overlap q.1 t s = overlap q.1 s t := by
    unfold overlap
    simp_rw [mul_comm (coeffs q.1 (slot m t) _)]
  rw [ho] at ht
  rw [← hs, abs_le] at h₁
  rw [← ht, abs_le] at h₂
  have h₃ := abs_le.mp (overlap_error hm q.1 s t)
  have h₄ := (segmentMin_lipschitz s t).dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le, segmentMin_original] at h₄
  have h₅ := abs_le.mp (hgap s)
  have h₆ := abs_le.mp (hgap t)
  unfold sameStepError
  unfold D x y at *
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1,
    h₄.2, h₅.1, h₅.2, h₆.1, h₆.2]

set_option maxHeartbeats 800000 in
-- The compact lower bound compares two quotients with dependent metric instances.
private theorem tree_modulus {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ s t : I, |e s + e t - 2 * finiteLifetimeCovariance e s t| < δ →
      dist ((P) s) ((P) t) < r := by
  let K := {p : I × I | r ≤ dist ((P) p.1) ((P) p.2)}
  have hp : Continuous (P) := continuous_finiteCodeProjection 1 e z z.continuous
  have hk : IsCompact K := (isClosed_le continuous_const
    ((hp.comp continuous_fst).dist (hp.comp continuous_snd))).isCompact
  let f (p : I × I) := |e p.1 + e p.2 - 2 * finiteLifetimeCovariance e p.1 p.2|
  have hcov : Continuous (fun p : I × I => finiteLifetimeCovariance e p.1 p.2) :=
    continuous_finiteLifetimeCovariance.comp
      (show Continuous (fun p : I × I => (e, p.1.val, p.2.val)) by fun_prop)
  have hf : Continuous f := by unfold f; fun_prop
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun s t _ => lt_of_not_ge fun hs => ?_⟩
    exact (Set.nonempty_iff_ne_empty.mp ⟨(s, t), hs⟩) h
  obtain ⟨p, hpk, hmin⟩ := hk.exists_isMinOn h hf.continuousOn
  refine ⟨f p, ?_, fun s t hs => lt_of_not_ge fun hst =>
    hs.not_ge (hmin (show (s, t) ∈ K from hst))⟩
  refine abs_pos.mpr ?_
  intro he
  have h₀ : dist ((P) p.1) ((P) p.2) = 0 := by
    change (chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z) p.1 p.2).toReal = 0
    rw [chainEDistance_zero_of_tree_same _ _ (show finiteTreeSame 1 e p.1 p.2 from he),
      ENNReal.toReal_zero]
  exact hr.not_ge ((show r ≤ dist ((P) p.1) ((P) p.2) from hpk).trans_eq h₀)

theorem eventual_same_step {m : ℕ → ℕ} {hm : ∀ n, 0 < m n}
    {q : ∀ n, PlaneLabelledTree (m n)} (htop : Tendsto m atTop atTop)
    (hx : Tendsto (fun n => centeredShapePath (q n).1) atTop
      (𝓝 (originalNormalizedRadialUnitPath e))) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ s t : I, vertex (hm n) (q n) s = vertex (hm n) (q n) t →
      dist ((P) s) ((P) t) < r := by
  obtain ⟨δ, hδ, h⟩ := tree_modulus e z hr
  have h₀ : Tendsto (fun n => sameStepError (q n).1 e) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sameStepError, dist_self, mul_zero, add_zero] using!
      (((hx.dist (tendsto_const_nhds (x := originalNormalizedRadialUnitPath e))).const_mul 4).add
        ((tendsto_ratio.comp htop).const_mul 12))
  filter_upwards [h₀.eventually (gt_mem_nhds hδ)] with n hn
  exact fun s t he => h s t ((same_step_error (hm n) (q n) e s t he).trans_lt hn)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
