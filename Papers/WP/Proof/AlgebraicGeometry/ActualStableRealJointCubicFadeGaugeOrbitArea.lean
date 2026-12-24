import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugeOrbitPeriod

/-! Uniform quadratic area control on every compact FN phase patch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x

local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Q₁" => K.N.metrics.curvature 0



local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)


open Cycles Function

variable {i : Index (families (stable_succ hr))}
  {x τ : RealModel (WP.dimension g (n + 1))}

theorem orbit_area_bound (p : K.PhasePatch i) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ interior hr i, p.weight x ≠ 0 → ∀ h s,
      ‖K.orbitArea p ε x h s‖ ≤
        C * ‖p.orbit x s - x‖ * ‖p.orbit x (s + h) - p.orbit x s‖ := by
  have hl : LocallyLipschitzOn p.outer (K.orbitConnection ε i) := by
    intro y hy
    have hc : ContDiffAt ℝ 1 (K.orbitConnection ε i) y :=
      ((K.orbitConnection_smooth ε i).contDiffAt
        (((Y₀).chartOpen i).mem_nhds (p.inside hy))).of_le (by simp)
    obtain ⟨L,U,hU,hL⟩ := hc.exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact p.compact hl
  refine ⟨L,L.coe_nonneg,fun x hx hw h s => ?_⟩
  have hy : x ∈ p.domain := p.covered (subset_closure hw)
  have hs := ((K.orbit_inside p hx hw).2 s).2.1
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact lipschitzOnWith_iff_norm_sub_le.mp hL (p.small hs) (p.small hy)

theorem orbit_mean_area (p : K.PhasePatch i) (hp : p.CenteredPatch) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ interior hr i, p.weight x ≠ 0 →
      ∃ k : ℝ, 0 < k ∧ Periodic (p.orbit x) k ∧ ∀ h,
        ‖(∫ s in (0 : ℝ)..k, K.orbitStep p ε (p.orbit x s) h) / k‖ ≤
          C * Metric.diam (Set.range (p.orbit x)) ^ 2 := by
  obtain ⟨C,hC,hb⟩ := K.orbit_area_bound p ε
  refine ⟨C,hC,fun x hx hw => ?_⟩
  obtain ⟨k,hk,hper,he⟩ := K.orbit_step_period p hp hx hw
  refine ⟨k,hk,hper,fun h => ?_⟩
  obtain ⟨_,ha⟩ := K.orbit_inside p hx hw
  have hr : Set.range (p.orbit x) ⊆ p.outer := by
    rintro _ ⟨s,rfl⟩
    exact p.small (ha s).2.1
  have hf := p.compact.isBounded.subset hr
  have hx' : x ∈ Set.range (p.orbit x) :=
    ⟨0,(p.phase x (p.covered (subset_closure hw)) hx).2.2.2.2.2.2.1⟩
  rw [he,norm_div,norm_neg,Real.norm_eq_abs k,abs_of_pos hk,div_le_iff₀ hk]
  have hu : ∀ s, ‖K.orbitArea p ε x h s‖ ≤ C * Metric.diam (Set.range (p.orbit x)) ^ 2 := by
    intro s
    rw [sq,← mul_assoc]
    have h₁ := Metric.dist_le_diam_of_mem hf (Set.mem_range_self s) hx'
    have h₂ := Metric.dist_le_diam_of_mem hf (Set.mem_range_self (s+h)) (Set.mem_range_self s)
    rw [dist_eq_norm] at h₁ h₂
    exact (hb x hx hw h s).trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC) h₂
      (norm_nonneg _) (mul_nonneg hC Metric.diam_nonneg))
  simpa only [sub_zero,abs_of_pos hk] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := k) (fun s _ => hu s))

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
