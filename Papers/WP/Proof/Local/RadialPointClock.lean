import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFanApproximation

/-! A uniform clock reads the entire radial empirical law, including the extra vertex. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open SignedPlaneTree OddBridge LimitComparison Boltzmann

/-- Read the uniform vertex using the exact rank clock on the marked tree. -/
def clockVertex (n : ℕ) (a : Input n) (t : I) : a.1.Point :=
  pointIndexEquiv (Nat.succ_pos n) a.1.1 (uniformRank (n+2) t)

/-- Distance to the sampled vertex or to the original distinguished vertex. -/
def clockRadius (n : ℕ) (a : Input n) (b : a.1.Point) (t : I) : ℝ :=
  graphD n a (clockVertex n a t) b

theorem measurable_clockRadius (n : ℕ) (a : Input n) (b : a.1.Point) :
    Measurable (clockRadius n a b) :=
  (measurable_of_countable (fun i : Fin (n+3) =>
    graphD n a (pointIndexEquiv (Nat.succ_pos n) a.1.1 i) b)).comp (measurable_uniformRank _)

variable {m : ℕ → ℕ} {x : ∀ n, Input (m n)} {p : Observation}

theorem rank_clock_visit (hm : Tendsto m atTop atTop)
    (hp : Tendsto (fun n => observe (m n) (x n)) atTop (𝓝 p)) (t : I) :
    Tendsto (fun n => visitTime (Nat.succ_pos (m n)) (x n).1.1
      (uniformRank (m n + 2) t)) atTop (𝓝 t) := by
  have hx : Tendsto (fun n => centeredShapePath (x n).1.1.1) atTop (𝓝 p.1.1.1) :=
    hp.fst_nhds.fst_nhds.fst_nhds
  have h₁ := tendsto_ratio.comp ((tendsto_add_atTop_nat 1).comp hm)
  have h₂ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    ((tendsto_add_atTop_nat 2).comp hm)
  have hr : Tendsto (fun n => rankTime (m n + 2) (uniformRank (m n + 2) t)) atTop (𝓝 t) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun _ => uniformRank_error _ _) h₂)
  have he : Tendsto (fun n => 1 / (((m n + 1 : ℕ) : ℝ) + 2)) atTop (𝓝 0) := by
    refine h₂.congr (fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h₃ := ((h₁.const_mul 2).mul (hx.norm.add (h₁.const_mul 3))).add he
  simp only [mul_zero, zero_mul, zero_add] at h₃
  exact hr.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun n => le_trans (dist_comm _ _).le (visitTime_gap _ _ _)) h₃)

theorem clockRadius_limits (hm : Tendsto m atTop atTop)
    (hp : Tendsto (fun n => observe (m n) (x n)) atTop (𝓝 p)) (h : p.2 ≠ 0)
    {t : I} (ht : t ≠ 0) :
    Tendsto (fun n => clockRadius (m n) (x n) (x n).2.1 t) atTop (𝓝 (p.1.2 (t, p.2))) ∧
    Tendsto (fun n => clockRadius (m n) (x n) none t) atTop
      (𝓝 (p.1.1.2 t + pathNegativeMinimum p.1.1.2)) := by
  let u (n : ℕ) := visitTime (Nat.succ_pos (m n)) (x n).1.1 (uniformRank (m n + 2) t)
  have hu : Tendsto u atTop (𝓝 t) := rank_clock_visit hm hp t
  have hr : Tendsto (fun n => rankTime (m n + 2) (uniformRank (m n + 2) t)) atTop (𝓝 t) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun _ => uniformRank_error _ _) (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        ((tendsto_add_atTop_nat 2).comp hm)))
  have hv : ∀ᶠ n in atTop, clockVertex (m n) (x n) t = readVertex (m n) (x n) (u n) := by
    filter_upwards [hr.eventually ((isOpen_ne_fun continuous_id
      (continuous_const (y := (0 : I)))).mem_nhds ht)] with n hn
    refine (point_visit _ _ ?_ (x n).1).symm
    intro he
    apply hn
    change rankTime (m n + 2) (uniformRank (m n + 2) t) = 0
    rw [he]
    exact Subtype.ext (by simp [rankTime])
  have hd := p.1.2.continuous.continuousAt.tendsto.comp
    (hu.prodMk_nhds (tendsto_const_nhds (x := p.2)))
  have hz := (p.1.1.2.continuous.continuousAt.tendsto.comp hu).add_const
    (pathNegativeMinimum p.1.1.2)
  constructor
  · refine hd.congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    filter_upwards [hv, eventual_approximation hm hp h (ε/2) (by positivity)] with n hn ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
    unfold clockRadius
    rw [hn]
    exact lt_of_le_of_lt (ha.2.1 (u n)) (by linarith)
  · refine hz.congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    filter_upwards [hv, eventual_approximation hm hp h (ε/2) (by positivity)] with n hn ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
    unfold clockRadius
    rw [hn]
    exact lt_of_le_of_lt (ha.2.2 (u n)) (by linarith)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
