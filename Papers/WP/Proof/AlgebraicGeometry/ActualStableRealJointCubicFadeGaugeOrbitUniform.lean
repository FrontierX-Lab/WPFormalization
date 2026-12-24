import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugeOrbitArea

/-! The signed orbit means decay uniformly up to the corners of the collision divisor. -/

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

theorem orbit_diameter_small (hK : ActualReflection hr₁ K.J) (p : K.PhasePatch i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ p.domain, y ∈ interior hr i → K.moment i y < r →
      Metric.diam (Set.range (p.orbit y)) < δ := by
  let D := {y | y ∈ p.domain ∧ y ∈ interior hr i}
  have hh := compact_small (a := δ) (S := D) p.compact (K.moment i)
    (fun y => Metric.diam (Set.range (p.orbit y))) (by
      intro x hx
      by_cases hz : (sectionAt hr t).coord i x = 0
      · left
        have hc := K.patch_collapse_nodes hK i x (p.inside hx) hz K.turns_all p
          (Metric.ball x (δ / 4)) (Metric.ball_mem_nhds _ (by positivity))
        filter_upwards [hc.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hd
        have hb := hy hd.1 hd.2
        refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (half_pos hδ).le ?_)
          (half_lt_self hδ)
        rintro _ ⟨s,rfl⟩ _ ⟨u,rfl⟩
        have hs := Metric.mem_ball.mp (hb s)
        have hu := Metric.mem_ball.mp (hb u)
        linarith [dist_triangle_right (p.orbit y s) (p.orbit y u) x]
      obtain ⟨r,hr',hh⟩ := away_pair hr (sectionFN (F₁) K.waist) K.O K.J K.reads i
        (x := x) (p.inside hx) t hz
      exact Or.inr ⟨r,hr',hh.filter_mono (nhdsWithin_mono _ (fun _ h => h.2.2))⟩)
  filter_upwards [hh] with r he y hy hs hm
  exact he y (p.small hy) ⟨hy,hs⟩ hm

theorem orbit_mean_small (hK : ActualReflection hr₁ K.J) (p : K.PhasePatch i)
    (hp : p.CenteredPatch) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ interior hr i, p.weight y ≠ 0 → K.moment i y < r →
      ∃ k : ℝ, 0 < k ∧ Periodic (p.orbit y) k ∧ ∀ h,
        ‖(∫ s in (0 : ℝ)..k, K.orbitStep p ε (p.orbit y s) h) / k‖ < δ := by
  obtain ⟨C,_,hb⟩ := K.orbit_mean_area p hp ε
  have hc : Continuous (fun z : ℝ => C * z ^ 2) := by fun_prop
  have hu : ∀ᶠ z : ℝ in 𝓝 0, C * z ^ 2 < δ :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨u,hu',hv⟩ := Metric.eventually_nhds_iff.mp hu
  filter_upwards [K.orbit_diameter_small hK p hu'] with r hr' y hy hw hm
  obtain ⟨k,hk,hper,he⟩ := hb y hy hw
  refine ⟨k,hk,hper,fun h => (he h).trans_lt (hv ?_)⟩
  rw [dist_zero_right,Real.norm_of_nonneg Metric.diam_nonneg]
  exact hr' y (p.covered (subset_closure hw)) hy hm

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
