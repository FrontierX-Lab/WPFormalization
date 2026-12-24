import Papers.WP.Proof.Topology.LineDisk.OpenIntervalChart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
open Set Filter
open scoped Topology

namespace WP.Topology.LineDiskCompactification

/-- Reparametrize the actual real line on the open unit interval. -/
def reparametrizedLine (g : C(ℝ, ℂ)) (t : ℝ) : ℂ := g (lineParameter t)

theorem continuousOn_reparametrizedLine (g : C(ℝ, ℂ)) :
    ContinuousOn (reparametrizedLine g) (Ioo (0 : ℝ) 1) :=
  g.continuous.comp_continuousOn continuousOn_lineParameter

theorem reparametrizedLine_at_left (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ))) :
    Tendsto (reparametrizedLine g) (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℂ)) :=
  hbot.comp lineParameter_at_left

theorem reparametrizedLine_at_right (g : C(ℝ, ℂ)) (htop : Tendsto g atTop (𝓝 (1 : ℂ))) :
    Tendsto (reparametrizedLine g) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
  htop.comp lineParameter_at_right

/-- The actual compactified curve. Endpoint limits, not additional endpoint
values assumed of a new map, prove its continuity. -/
def intervalCurve (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) : C(unitInterval, ℂ) where
  toFun t := extendFrom (Ioo (0 : ℝ) 1) (reparametrizedLine g) t.val
  continuous_toFun :=
    (continuousOn_Icc_extendFrom_Ioo (continuousOn_reparametrizedLine g)
      (reparametrizedLine_at_left g hbot) (reparametrizedLine_at_right g htop)).comp_continuous
      continuous_subtype_val (fun t => t.property)

@[simp] theorem intervalCurve_zero (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) : intervalCurve g hbot htop 0 = -1 :=
  eq_lim_at_left_extendFrom_Ioo (by norm_num) (reparametrizedLine_at_left g hbot)

@[simp] theorem intervalCurve_one (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) : intervalCurve g hbot htop 1 = 1 :=
  eq_lim_at_right_extendFrom_Ioo (by norm_num) (reparametrizedLine_at_right g htop)

theorem intervalCurve_on_interior (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (t : unitInterval)
    (ht : t ∈ Ioo (0 : unitInterval) 1) :
    intervalCurve g hbot htop t = g (lineParameter t.val) :=
  extendFrom_eq (subset_closure ht) (continuousOn_reparametrizedLine g t.val ht)

/-- The interior of the compactified curve is exactly the original entire
real-line range; neither tails nor finite pieces are dropped. -/
theorem intervalCurve_interior_image (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) :
    intervalCurve g hbot htop '' Ioo (0 : unitInterval) 1 = Set.range g := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨lineParameter t.val, (intervalCurve_on_interior g hbot htop t ht).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨t, ht, hx⟩ := lineParameter_surjOn (Set.mem_univ x)
    let u : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
    have hu : u ∈ Ioo (0 : unitInterval) 1 := ht
    refine ⟨u, hu, ?_⟩
    rw [intervalCurve_on_interior g hbot htop u hu]
    exact congrArg g hx

end WP.Topology.LineDiskCompactification
