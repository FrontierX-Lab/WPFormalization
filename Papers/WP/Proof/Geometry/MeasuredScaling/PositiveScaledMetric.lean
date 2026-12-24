import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-! Positive rescaling on the ORIGINAL carrier and ORIGINAL topology. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.MeasuredGeometry
open Set Metric

lemma positive_scaled_isOpen_iff {α:Type u} [MetricSpace α] (a:ℝ) (ha:0<a) (s:Set α) :
    IsOpen s ↔ ∀x∈s,∃ε>0,∀y,a*dist x y<ε→y∈s := by
  constructor
  · intro hs x hx
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hs x hx
    refine ⟨a*r,mul_pos ha hr,?_⟩
    intro y hy
    apply hball
    change dist y x<r
    rw [dist_comm]
    exact (mul_lt_mul_iff_right₀ ha).mp hy
  · intro hs
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r,hr,hball⟩:=hs x hx
    refine ⟨r/a,div_pos hr ha,?_⟩
    intro y hy
    apply hball y
    have hxy:dist x y<r/a:=by simpa only [Metric.mem_ball,dist_comm] using hy
    have hm:dist x y*a<r:=(lt_div_iff₀ ha).mp hxy
    simpa only [mul_comm] using hm

@[instance_reducible] noncomputable def positiveScaledMetric {α:Type u} [MetricSpace α] (a:ℝ) (ha:0<a) : MetricSpace α :=
  MetricSpace.ofDistTopology (fun x y=>a*dist x y)
    (fun x=>by rw [dist_self,mul_zero])
    (fun x y=>by rw [dist_comm])
    (fun x y z=>by
      calc
        a*dist x z≤a*(dist x y+dist y z):=mul_le_mul_of_nonneg_left (dist_triangle x y z) ha.le
        _=a*dist x y+a*dist y z:=mul_add _ _ _)
    (positive_scaled_isOpen_iff a ha)
    (fun x y h=>eq_of_dist_eq_zero ((mul_eq_zero.mp h).resolve_left ha.ne'))

lemma positiveScaledMetric_topology {α:Type u} [m:MetricSpace α] (a:ℝ) (ha:0<a) :
    (positiveScaledMetric (α:=α) a ha).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := rfl

lemma positiveScaledMetric_dist {α:Type u} [MetricSpace α] (a:ℝ) (ha:0<a) (x y:α) :
    (letI:=positiveScaledMetric (α:=α) a ha;dist x y)=a*dist x y := rfl

lemma positiveScaledMetric_ball {α:Type u} [MetricSpace α] (a:ℝ) (ha:0<a) (x:α) (r:ℝ) :
    (letI:=positiveScaledMetric (α:=α) a ha;Metric.ball x r)=Metric.ball x (r/a) := by
  ext y
  change a*dist y x<r ↔ dist y x<r/a
  rw [lt_div_iff₀ ha,mul_comm]

lemma positiveScaledMetric_closedBall {α:Type u} [MetricSpace α] (a:ℝ) (ha:0<a) (x:α) (r:ℝ) :
    (letI:=positiveScaledMetric (α:=α) a ha;Metric.closedBall x r)=Metric.closedBall x (r/a) := by
  ext y
  change a*dist y x≤r ↔ dist y x≤r/a
  rw [le_div_iff₀ ha,mul_comm]

lemma positiveScaledMetric_proper {α:Type u} [MetricSpace α] [ProperSpace α] (a:ℝ) (ha:0<a) :
    letI:=positiveScaledMetric (α:=α) a ha;ProperSpace α := by
  apply @ProperSpace.mk α (positiveScaledMetric (α:=α) a ha).toPseudoMetricSpace
  intro x r
  rw [positiveScaledMetric_closedBall a ha x r]
  exact isCompact_closedBall x (r/a)

end WP.V5.MeasuredGeometry
