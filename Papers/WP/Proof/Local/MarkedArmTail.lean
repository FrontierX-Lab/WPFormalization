import Papers.WP.Proof.Local.MarkedArmBudget

/-! Uniform 24th moment tail along a single ancestral arm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def armBudget (L : ℝ) :=
  L * (armStepMean 1 + 2) + L * (armStepMean 23 + 2)

def armRate (L v : ℝ) :=
  ENNReal.ofReal (Real.exp (2 ^ (24:ℕ) * armBudget L)) / ENNReal.ofReal (v ^ 24)

def armEvent (u v : List ℕ) (R x : ℝ) : Set FiniteTree :=
  {t | x ≤ |R⁻¹ * (ordinarySpatialRankLabel u t - ordinarySpatialRankLabel (fork u v) t)|}

theorem arm_tail {s : MarkedSpatialShape} (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    {N D : ℕ} (hn : 0 < N) {a b : ℝ} (h₁ : s.code ∉ badPrefix 1 D a)
    (h₂ : s.code ∉ badPrefix 23 D b) {u : List ℕ} (hu : u ∈ s.cylinder.rankPaths)
    (hd : u.length ≤ D) (v : List ℕ) {R L : ℝ} (hR : 1 ≤ R)
    (ha : a ≤ L * R ^ 2) (hb : b ≤ L * R ^ 2)
    (hdist : (↑(u.length - shared u v) : ℝ) ≤ L * R ^ 2) {x : ℝ} (hx : 0 < x) :
    let μ := ChildLaw.conditionedChild N
    let A := {t | ordinaryMarkedWordReadout t = s.code}
    μ (armEvent u v R x ∩ A) ≤ μ A * armRate L x := by
  have hp := fork_prefix u v
  have hc : s.armCost 22 (fork u v) u R⁻¹ ≤ armBudget L :=
    add_le_add (arm_budget_term (by decide) h₁ hu hd v hR ha hdist)
      (arm_budget_term (by decide) h₂ hu hd v hR hb hdist)
  have h := s.site_projection_bound hs N hn (armWeight R⁻¹) (armPaths (fork u v) u)
    22 (by decide) x hx (s.arm_control_all hs hp _ _)
      ((s.cost_arm hs hp _ _).le.trans hc)
  simpa only [arm_linear,armEvent,armRate] using h

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
