import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFan
import Batteries.Tactic.OpenPrivate

/-! Approximate all contour distances and both marked distance profiles
uniformly by the original graph, sampling from the uniform vertex clock. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison Boltzmann SignedPlaneTree
open private tendsto_visit from
Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointConvergence

section Fixed

variable (n : ℕ) (x : Input n)

def graphD : x.1.Point → x.1.Point → ℝ := pointDist (Nat.succ_pos n) x.1.1

def readVertex : I → x.1.Point := point (Nat.succ_pos n) x.1

def finiteFan (A : ℝ) (k j i l : ℕ) : Prop :=
  Fan (graphD n x) (readVertex n x 0) none x.2.1 A k j i (tolerance l)

theorem low_error (s : I) :
    |graphD n x (readVertex n x s) none -
      ((observe n x).1.1.2 s + pathNegativeMinimum (observe n x).1.1.2)| ≤ 2 * scale (n + 1) := by
  let h := Nat.succ_pos n
  let v := vertex h x.1.1 s
  let c := (originalPlaneLabelledTreeContour h x.1.1).contour
  let a := scale (n + 1)
  let Z := planeLabelPath h a x.1.1
  have he : ((c.successorGraph.dist (some v) none : ℕ) : ℝ) =
      (c.label v : ℝ) - c.minimum + 1 := by
    exact_mod_cast c.successorGraph_dist_point v
  have ha : |Z s - a * c.label v| ≤ a := slot_label_error h x.1.1 s
  have hp : 0 ≤ a := (scale_pos _).le
  have hmin : pathNegativeMinimum Z = a * -(c.minimum : ℝ) := by
    rw [show Z = planeLabelPath h a x.1.1 from rfl, planeLabelPath_minimum _ _ _ hp,
      finiteNegativeMinimum, Int.cast_neg]
  change |a * (c.successorGraph.dist (some v) none : ℝ) - (Z s + pathNegativeMinimum Z)| ≤ 2 * a
  rw [he, hmin, abs_le]
  constructor <;> linarith only [abs_le.mp ha, hp]

theorem read_vertex_index (hi : index n x ≠ 0) :
    readVertex n x (time n x) = x.2.1 := by
  unfold readVertex time
  rw [point_visit _ _ hi, index, Equiv.apply_symm_apply]

end Fixed

variable {m : ℕ → ℕ} {x : ∀ r, Input (m r)} {p : Observation}

private theorem low_approx (hm : Tendsto m atTop atTop)
    (hx : Tendsto (fun r => observe (m r) (x r)) atTop (𝓝 p)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ s,
      |graphD (m r) (x r) (readVertex (m r) (x r) s) none -
        (p.1.1.2 s + pathNegativeMinimum p.1.1.2)| ≤ ε := by
  have ha := (markScale_tendsto.comp ((tendsto_add_atTop_nat 1).comp hm)).const_mul 2
  have hz := hx.fst_nhds.fst_nhds.snd_nhds
  have hg := ha.add ((hz.dist (tendsto_const_nhds (x := p.1.1.2))).const_mul 2)
  rw [dist_self, mul_zero, add_zero] at hg
  filter_upwards [hg.eventually (gt_mem_nhds hε)] with r hr s
  let Z := (observe (m r) (x r)).1.1.2
  have hs : dist (Z s) (p.1.1.2 s) ≤ dist Z p.1.1.2 := ContinuousMap.dist_apply_le_dist s
  have hmin := pathNegativeMinimum_lipschitz.dist_le_mul Z p.1.1.2
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le] at hmin
  rw [Real.dist_eq, abs_le] at hs
  change 2 * scale (m r + 1) + 2 * dist Z p.1.1.2 < ε at hr
  have h₁ := abs_le.mp (low_error (m r) (x r) s)
  rw [abs_le]
  constructor <;> linarith only [hs, hmin, hr, h₁]

theorem eventual_approximation (hm : Tendsto m atTop atTop)
    (hx : Tendsto (fun r => observe (m r) (x r)) atTop (𝓝 p))
    (hp : p.2 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in atTop, Approximates p (graphD (m r) (x r)) (readVertex (m r) (x r))
      none (x r).2.1 ε := by
  have htop := (tendsto_add_atTop_nat 1).comp hm
  have hd := tendstoUniformly_slotDistance (q := fun r => (x r).1.1)
    (hm := fun r => Nat.succ_pos (m r)) htop hx.fst_nhds.snd_nhds
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.1.2.continuous) (ε / 2) (by positivity)
  have ht : Tendsto (fun r => time (m r) (x r)) atTop (𝓝 p.2) := tendsto_visit hm hx
  have hne : ∀ᶠ s in 𝓝 p.2, s ≠ 0 :=
    (isOpen_ne_fun continuous_id continuous_const).mem_nhds hp
  filter_upwards [hx.snd_nhds.eventually hne, (Metric.tendsto_nhds.mp ht δ hδ),
    Metric.tendstoUniformly_iff.mp hd (ε / 2) (by positivity), low_approx hm hx ε hε]
    with r hr ht' hdist hlow
  have hi : index (m r) (x r) ≠ 0 := by
    intro h
    apply hr
    change rankTime (m r + 2) (index (m r) (x r)) = 0
    rw [h]
    exact Subtype.ext (by simp [rankTime])
  let f := readVertex (m r) (x r)
  let D := graphD (m r) (x r)
  have hh (s t : I) : dist (D (f s) (f t)) (p.1.2 (s, t)) < ε / 2 :=
    (dist_comm _ _).trans_lt (hdist (s, t))
  refine ⟨fun s t => (hh s t).le.trans (half_le_self hε.le), ?_, hlow⟩
  intro s
  let t := time (m r) (x r)
  have he : dist (p.1.2 (s, t)) (p.1.2 (s, p.2)) < ε / 2 := hg (by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact ht')
  have h := (dist_triangle _ _ _).trans_lt (add_lt_add (hh s t) he)
  rw [add_halves, Real.dist_eq, show f t = _ from read_vertex_index _ _ hi] at h
  exact h.le

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
