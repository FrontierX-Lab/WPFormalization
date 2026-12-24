import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceUpper
import Batteries.Tactic.OpenPrivate

/-! Interpolate the finite graph isometrically embedded by its distance
vectors. This gives continuous pseudometrics with uniform slot errors. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open private lineAt lineAt_continuousOn lineAt_natCast from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelPath
open private one_step from
Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkInterpolation

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (C)
local notation "Slot" => Fin (2 * m + 1)
local notation "D" => ((2 * m : ℕ) : ℝ)

def cornerDistance (i j : ℕ) : ℝ :=
  scale m * (L).successorGraph.dist (some ((L).corner i)) (some ((L).corner j))

theorem cornerDistance_comm (i j : ℕ) : cornerDistance hm q i j = cornerDistance hm q j i := by
  unfold cornerDistance
  rw [SimpleGraph.dist_comm]

theorem cornerDistance_triangle (i j k : ℕ) :
    cornerDistance hm q i k ≤ cornerDistance hm q i j + cornerDistance hm q j k := by
  let v (a : ℕ) := some ((L).corner a)
  have h : (L).successorGraph.dist (v i) (v k) ≤ (L).successorGraph.dist (v i) (v j) +
      (L).successorGraph.dist (v j) (v k) := (C).repointed_successorGraph_connected.dist_triangle
  unfold cornerDistance
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (scale_pos m).le

theorem cornerDistance_step (k : ℕ) : cornerDistance hm q k (k + 1) ≤ 3 * scale m := by
  let z (i : ℕ) := (L).label ((L).corner i)
  have h : |z (k + 1) - z k| ≤ 1 := by
    have h := one_step (originalPlaneSpatialTree q) 0 ⟨k % _, Nat.mod_lt _ (C).size_pos⟩
    simp only [Nat.mod_add_mod] at h
    exact h
  let b := min (z k) (z (k + 1))
  have h₁ := (L).successorGraph_dist_le_arc k (k + 1) (Nat.le_succ k) b
    (le_min ((L).minimum_le _) ((L).minimum_le _)) (by
      intro j hj hj'
      rcases show j = k ∨ j = k + 1 by omega with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _)
  change ((L).successorGraph.dist _ _ : ℤ) ≤ z k + z (k + 1) - 2 * b + 2 at h₁
  have ht : (L).successorGraph.dist (some ((L).corner k)) (some ((L).corner (k + 1))) ≤ 3 := by
    rw [abs_le] at h
    unfold b at h₁
    omega
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (scale_pos m).le

private def vector (k : ℕ) (i : Slot) := cornerDistance hm q k i.val

private theorem vector_dist (i j : Slot) :
    dist (vector hm q i.val) (vector hm q j.val) = cornerDistance hm q i.val j.val := by
  have hpos : 0 ≤ cornerDistance hm q i.val j.val :=
    mul_nonneg (scale_pos _).le (Nat.cast_nonneg _)
  apply le_antisymm
  · apply (dist_pi_le_iff hpos).mpr
    intro k
    have ha := cornerDistance_triangle hm q i.val j.val k.val
    have hb := cornerDistance_triangle hm q j.val i.val k.val
    rw [cornerDistance_comm hm q j.val i.val] at hb
    unfold vector
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [ha, hb]
  have h := dist_le_pi_dist (vector hm q i.val) (vector hm q j.val) j
  have he : vector hm q j.val j = 0 := by simp [vector, cornerDistance]
  rw [he, Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ vector hm q i.val j from hpos)] at h
  exact h

private def curve : C(I, Slot → ℝ) :=
  ⟨fun t i => lineAt (fun k => vector hm q k i) (D * t.val), by
    apply continuous_pi
    intro i
    apply (lineAt_continuousOn (fun k => vector hm q k i) (2 * m)).comp_continuous
      (continuous_const.mul continuous_subtype_val)
    intro x
    exact ⟨mul_nonneg (by positivity) x.property.1,
      mul_le_of_le_one_right (by positivity) x.property.2⟩⟩

private theorem curve_gap (s : I) :
    dist (curve hm q s) (vector hm q (slot m s).val) ≤ 3 * scale m := by
  have hp := scale_pos m
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  let k := (slot m s).val
  let f (j : ℕ) := vector hm q j i
  have h₁ := cornerDistance_triangle hm q (k + 1) k i.val
  rw [cornerDistance_comm hm q (k + 1) k] at h₁
  have h₂ := cornerDistance_triangle hm q k (k + 1) i.val
  have h₃ := cornerDistance_step hm q k
  have hf : |f (k + 1) - f k| ≤ 3 * scale m := by
    unfold f vector
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, h₃]
  change |f k + (D * s.val - k) * (f (k + 1) - f k) - f k| ≤ _
  have hk : (k : ℝ) ≤ D * s.val := Nat.floor_le (mul_nonneg (by positivity) s.property.1)
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.mpr hk)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_iff_le_add'.mpr
    (Nat.lt_floor_add_one _).le)).trans hf

def distancePath : C(I × I, ℝ) :=
  ⟨fun p => dist (curve hm q p.1) (curve hm q p.2), by fun_prop⟩

theorem distancePath_error (s t : I) :
    dist (distancePath hm q (s, t)) (slotDistance hm q s t) ≤ 6 * scale m := by
  have h := dist_dist_dist_le (curve hm q s) (curve hm q t)
    (vector hm q (slot m s).val) (vector hm q (slot m t).val)
  rw [vector_dist] at h
  exact h.trans ((add_le_add (curve_gap hm q s) (curve_gap hm q t)).trans_eq (by ring))

theorem distancePath_nonneg (s t : I) : 0 ≤ distancePath hm q (s, t) := by
  change 0 ≤ dist (curve hm q s) (curve hm q t)
  exact dist_nonneg

theorem distancePath_gap (s t u v : I) :
    dist (distancePath hm q (s, t)) (distancePath hm q (u, v)) ≤
      distancePath hm q (s, u) + distancePath hm q (t, v) :=
  dist_dist_dist_le (curve hm q s) (curve hm q t) (curve hm q u) (curve hm q v)

theorem distancePath_grid (s t : I) (hs : D * s.val = ((slot m s).val : ℝ))
    (ht : D * t.val = ((slot m t).val : ℝ)) :
    distancePath hm q (s, t) = slotDistance hm q s t := by
  have h (u : I) (hu : D * u.val = ((slot m u).val : ℝ)) :
      curve hm q u = vector hm q (slot m u).val := by
    funext i
    change lineAt (fun k => vector hm q k i) (D * u.val) = _
    rw [hu, lineAt_natCast]
  change dist (curve hm q s) (curve hm q t) = _
  rw [h s hs, h t ht, vector_dist]
  rfl


private abbrev Path := C(I, ℝ)
private abbrev Distances := C(I × I, ℝ)

def planeTriple : (Path × Path) × Distances :=
  (planePair hm q, distancePath hm q)

def planeTripleLaw (n : ℕ) : ProbabilityMeasure ((Path × Path) × Distances) :=
  ⟨((uniformPlaneLabelledTree (n + 1)).map (planeTriple (Nat.succ_pos n))).toMeasure,
    inferInstance⟩

theorem planeTripleLaw_fst (n : ℕ) :
    (planeTripleLaw n : Measure ((Path × Path) × Distances)).fst =
      (planePairLaw n : Measure (Path × Path)) := by
  change (((uniformPlaneLabelledTree (n + 1)).map (planeTriple (Nat.succ_pos n))).toMeasure.map
      Prod.fst) = _
  rw [PMF.toMeasure_map _ _ continuous_fst.measurable, PMF.map_comp]
  rfl

theorem tendstoUniformly_slotDistance {m : ℕ → ℕ} {hm : ∀ n, 0 < m n}
    {q : ∀ n, PlaneLabelledTree (m n)} {d : Distances}
    (htop : Tendsto m atTop atTop)
    (hd : Tendsto (fun n => distancePath (hm n) (q n)) atTop (𝓝 d)) :
    TendstoUniformly (fun n (p : I × I) => slotDistance (hm n) (q n) p.1 p.2) d atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h : Tendsto (fun n => dist d (distancePath (hm n) (q n)) + 6 * scale (m n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, dist_self, mul_zero, add_zero] using!
      ((tendsto_const_nhds (x := d)).dist hd).add ((markScale_tendsto.comp htop).const_mul 6)
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  rintro ⟨s, t⟩
  refine (dist_triangle _ (distancePath (hm n) (q n) (s, t)) _).trans_lt ?_
  exact (add_le_add (ContinuousMap.dist_apply_le_dist (s, t))
    (distancePath_error (hm n) (q n) s t)).trans_lt hn

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
