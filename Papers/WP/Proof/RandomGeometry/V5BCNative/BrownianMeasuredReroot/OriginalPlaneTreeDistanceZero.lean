import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceCrossing
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistinctMinima
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDualOrbitCore

/-! Uniform limits of the original slot distances identify all tree points.
An interval with one intervening minimum splits into two strict intervals. -/

noncomputable section
set_option autoImplicit false

open Set Filter WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open OddBridge

theorem slotDistance_triangle {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (s u t : I) :
    slotDistance hm q s t ≤ slotDistance hm q s u + slotDistance hm q u t := by
  let c := originalPlaneLabelledTreeContour hm q
  let v (a : I) := some (c.contour.corner (slot m a).val)
  have h : c.contour.successorGraph.dist (v s) (v t) ≤
      c.contour.successorGraph.dist (v s) (v u) + c.contour.successorGraph.dist (v u) (v t) :=
    c.repointed_successorGraph_connected.dist_triangle
  unfold slotDistance
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (scale_pos m).le

variable {m : ℕ → ℕ} {hm : ∀ n, 0 < m n} {q : ∀ n, PlaneLabelledTree (m n)}
  {x : C(I, ℝ)} {d : C(I × I, ℝ)}

local notation "J" => fun n (p : I × I) => slotDistance (hm n) (q n) (Prod.fst p) (Prod.snd p)

theorem limit_nonneg (h : TendstoUniformly (J) d atTop) (s t : I) : 0 ≤ d (s, t) := by
  refine ge_of_tendsto' (h.tendsto_at (s, t)) ?_
  exact fun n => mul_nonneg (scale_pos _).le (Nat.cast_nonneg _)

theorem limit_self (h : TendstoUniformly (J) d atTop) (s : I) : d (s, s) = 0 := by
  have h' := h.tendsto_at (s, s)
  simp only [slotDistance, SimpleGraph.dist_self, Nat.cast_zero, mul_zero] at h'
  exact tendsto_nhds_unique h' tendsto_const_nhds

theorem limit_comm (h : TendstoUniformly (J) d atTop) (s t : I) : d (s, t) = d (t, s) :=
  tendsto_nhds_unique (h.tendsto_at (s, t)) ((h.tendsto_at (t, s)).congr' <|
    Eventually.of_forall (fun _ => slotDistance_comm _ _ _ _))

theorem limit_triangle (h : TendstoUniformly (J) d atTop) (s u t : I) :
    d (s, t) ≤ d (s, u) + d (u, t) :=
  le_of_tendsto_of_tendsto' (h.tendsto_at (s, t))
    ((h.tendsto_at (s, u)).add (h.tendsto_at (u, t)))
    (fun _ => slotDistance_triangle _ _ _ _ _)

private theorem box {s t : I} (hst : s < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : I, s < u ∧ u < v ∧ v < t ∧
      ∀ a ∈ Icc s u, ∀ b ∈ Icc v t, dist (a, b) (s, t) < ε := by
  change s.val < t.val at hst
  let δ := min ((t.val - s.val) / 3) (ε / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ' : δ < ε := (min_le_right _ _).trans_lt (by linarith)
  have hm : s.val + δ < t.val - δ := by
    linarith only [hst, show δ ≤ (t.val - s.val) / 3 from min_le_left _ _]
  let u : I := ⟨s.val + δ, by linarith [s.property.1], by linarith [t.property.2]⟩
  let v : I := ⟨t.val - δ, by linarith [s.property.1], by linarith [t.property.2]⟩
  refine ⟨u, v, lt_add_of_pos_right _ hδ, hm, sub_lt_self _ hδ, ?_⟩
  intro a ha b hb
  change s.val ≤ a.val ∧ a.val ≤ s.val + δ at ha
  change t.val - δ ≤ b.val ∧ b.val ≤ t.val at hb
  change max |a.val - s.val| |b.val - t.val| < ε
  rw [abs_of_nonneg (sub_nonneg.mpr ha.1), abs_of_nonpos (sub_nonpos.mpr hb.2)]
  exact max_lt (by linarith) (by linarith)

private theorem eventual_crossing (htop : Tendsto m atTop atTop)
    (hx : Tendsto (fun n => centeredShapePath (q n).1) atTop (𝓝 x))
    (s u v t : I) (hsu : s < u) (huv : u < v) (hvt : v < t)
    (hup : ∀ w ∈ Ioo s t, max (x s) (x t) < x w) :
    ∀ᶠ n in atTop, ∃ a ∈ Icc s u, ∃ b ∈ Icc v t, slotDistance (hm n) (q n) a b = 0 := by
  obtain ⟨w, hw, he⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr huv.le) x.continuous.continuousOn
  have hpos := hup w ⟨hsu.trans_le hw.1, hw.2.trans_lt hvt⟩
  let e (n : ℕ) := dist (centeredShapePath (q n).1) x + 3 * OddBridge.ratio (m n)
  have hE : Tendsto (fun n => 2 * e n) atTop (𝓝 0) := by
    simpa only [dist_self, mul_zero, add_zero, Function.comp_def] using!
      (((hx.dist (tendsto_const_nhds (x := x))).add
        ((tendsto_ratio.comp htop).const_mul 3)).const_mul 2)
  filter_upwards [hE.eventually (gt_mem_nhds (sub_pos.mpr hpos))] with n hn
  apply slotDistance_crossing _ _ _ _ _ _ hsu.le huv.le hvt.le
  intro a ha
  let H (b : I) := planeDyckPrefixHeight (q n).1.val (slot (m n) b).val
  have h (b : I) : |OddBridge.ratio (m n) * H b - x b| ≤ e n := by
    have h₁ := abs_le.mp (height_floor_error (q n).1 b)
    have h₂ := ContinuousMap.dist_apply_le_dist (f := centeredShapePath (q n).1) (g := x) b
    rw [Real.dist_eq, abs_le] at h₂
    unfold e H
    exact abs_le.mpr ⟨by linarith only [h₁.2, h₂.1], by linarith only [h₁.1, h₂.2]⟩
  have ha' : x w ≤ x a := he ha
  change 2 * e n < x w - max (x s) (x t) at hn
  have aux (b : I) (hb : x b ≤ max (x s) (x t)) : H b < H a := by
    have hh : OddBridge.ratio (m n) * H b < OddBridge.ratio (m n) * H a := by
      linarith only [ha', hn, hb, (abs_le.mp (h b)).2, (abs_le.mp (h a)).1]
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left hh (ratio_pos _).le)
  exact max_lt (aux s (le_max_left _ _)) (aux t (le_max_right _ _))

theorem limit_strict_tree (htop : Tendsto m atTop atTop)
    (hx : Tendsto (fun n => centeredShapePath (q n).1) atTop (𝓝 x))
    (h : TendstoUniformly (J) d atTop)
    {s t : I} (hst : s < t) (hup : ∀ w ∈ Ioo s t, max (x s) (x t) < x w) :
    d (s, t) = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne (limit_nonneg h s t) (Ne.symm hn)
  have hp' : 0 < d (s, t) / 2 := half_pos hp
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (d.continuous.continuousAt (x := (s, t))) _ hp'
  obtain ⟨u, v, hsu, huv, hvt, hbox⟩ := box hst hδ
  obtain ⟨n, ⟨a, ha, b, hb, he⟩, hh⟩ :=
    ((eventual_crossing (hm := hm) (q := q) htop hx s u v t hsu huv hvt hup).and
      (Metric.tendstoUniformly_iff.mp h _ hp')).exists
  have h₁ := hcont (hbox a ha b hb)
  have h₂ : dist (d (a, b)) (slotDistance (hm n) (q n) a b) < _ := hh (a, b)
  rw [he, Real.dist_eq, sub_zero, abs_lt] at h₂
  rw [Real.dist_eq, abs_lt] at h₁
  linarith only [h₁.1, h₂.2]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
