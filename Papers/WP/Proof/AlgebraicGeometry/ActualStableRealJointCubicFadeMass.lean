import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeRead

/-! Evaluate the physical moment against the unmasked WP measure. -/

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

local notation "C" => Fin (Exists.choose (finite hr))

theorem base_integrable {f : ℝ → ℝ} (hf : Continuous f) (l : C) :
    Integrable (K.baseDensity f l) := by
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hi := K.uncut_mass.1 l
  refine (hi.norm.const_mul c).mono' ?_ ?_
  · exact (hf.measurable.comp (K.moment_measurable _)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  filter_upwards with y
  rw [baseDensity,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (hc _ (pairMoment_bounds 0 t.succ (K.projection ((W₁).chart l) y))) (norm_nonneg _)

theorem base_integral (hc : K.commonSweeps) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : OnStrip (a / d₀ / 4) f) :
    (∑ l, ∫ y, K.baseDensity f l y) = chartMoment hr t a f := by
  have h := K.base_read hc hf hs
  refine tendsto_nhds_unique ?_ h.2
  refine tendsto_finsetSum Finset.univ fun l _ => ?_
  refine tendsto_integral_of_dominated_convergence (fun y => ‖K.baseDensity f l y‖)
    (fun j => (h.1 j l).aestronglyMeasurable) (K.base_integrable hf l).norm ?_ ?_
  · intro j
    filter_upwards with y
    unfold baseLayer baseDensity
    dsimp only
    by_cases hy : y ∈ interior hr ((W₁).chart l)
    · rw [Set.indicator_of_mem hy]
      have hb : ‖K.barrier j ((W₁).chart l) y‖ ≤ 1 :=
        (K.shield_regular (shieldSize_bounds j).1
          (le_trans (shieldSize_bounds j).2 (by norm_num)) _ hy).2
      simp only [norm_mul]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) hb
    rw [Set.indicator_of_notMem hy,mul_zero,norm_zero]
    exact norm_nonneg _
  filter_upwards [small_full hr l] with y hy
  by_cases hw : (W₁).weight l y = 0
  · simp [baseLayer,baseDensity,Set.indicator,hw]
  have hI : y ∈ interior hr ((W₁).chart l) := hy hw
  have ht := K.shield_limit shieldSize_limit (fun j => (shieldSize_bounds j).1)
    ((W₁).chart l) y
  simp only [baseLayer,baseDensity,Set.indicator_of_mem hI]
  simpa only [mul_one,barrier] using
    ((ht.const_mul ((W₁).weight l y)).mul_const
      (liouville ((Q₁) ((W₁).chart l) y))).const_mul (f (K.momentAt l y))

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
