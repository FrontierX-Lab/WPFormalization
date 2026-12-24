import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendContraction

/-! Pass smooth local measurements to the genuine WP form on the full compact support. -/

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

open Physical.Boundary
local notation "I" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "W" b:max => Cutoff.realSupport (FiniteCover.piece V₀ b)

variable (l : Fin (Exists.choose (finite hr)))

def fadeCurv (j : ℕ) : V → Alt d₀ 2 :=
  (Physical.regular hr₁ 0 ((K.N.metrics.gauge 0 K.height).truncate j)).val.val (I l)

def passes (F : V → Alt d₀ 2 → ℝ) : Prop :=
  ∀ f : V → ℝ, ContinuousOn f (W l) →
    (∀ j, Integrable ((W l).indicator (fun x => f x * F x (K.fadeCurv l j x)))) ∧
    Integrable ((W l).indicator (fun x => f x * F x ((Q₁) (I l) x))) ∧
    Tendsto (fun j => ∫ x, (W l).indicator (fun y => f y * F y (K.fadeCurv l j y)) x)
      atTop (𝓝 (∫ x, (W l).indicator (fun y => f y * F y ((Q₁) (I l) y)) x))

set_option maxHeartbeats 1400000 in
-- The derivative of the partition weight need not be dominated by the weight itself.
theorem passes_volume {A : V → Alt d₀ 2} (ha : ContinuousOn A (W l)) :
    K.passes l (fun x Q => liouville (Q + A x)) := by
  intro φ hφ
  let w := (fullCover hr).normalized R₁ l
  have h : UniformPerturbations K.N K.height w := K.bound l
  let G := K.N.metrics.gauge 0 K.height
  let f := fun j => (W l).indicator (fun x => φ x * liouville (K.fadeCurv l j x + A x))
  let F := (W l).indicator (fun x => φ x * liouville ((Q₁) (I l) x + A x))
  have hs : IsCompact (W l) := ((V₀).piece l).compactReal
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn ha
  obtain ⟨b,hb,hn,hv⟩ := h |R| (abs_nonneg R)
  obtain ⟨c,hc⟩ := hs.exists_bound_of_continuousOn hφ
  have hm (j : ℕ) : AEStronglyMeasurable (f j) volume := by
    have hq : ContinuousOn (K.fadeCurv l j) (W l) :=
      ((Physical.regular hr₁ 0 (G.truncate j)).val.property.1 w.target).continuousOn.mono
        (fun _ hx => w.inside hx)
    refine (aestronglyMeasurable_indicator_iff hs.measurableSet).mpr ?_
    exact (hφ.mul ((liouville_continuous _).comp_continuousOn (hq.add ha))).aestronglyMeasurable
      hs.measurableSet
  have hle (j) : ∀ᵐ x, ‖f j x‖ ≤ |c| * b x := by
    filter_upwards [smooth_full hr₁ w] with x hx
    by_cases hz : x ∈ W l
    · unfold f
      rw [Set.indicator_of_mem hz,norm_mul]
      exact mul_le_mul ((hc x hz).trans (le_abs_self c))
        (hv x (hx hz) j _ ((hR x hz).trans (le_abs_self R))) (norm_nonneg _) (abs_nonneg _)
    rw [show f j x = 0 from Set.indicator_of_notMem hz _,norm_zero]
    exact mul_nonneg (abs_nonneg _) (hn _)
  have he : ∀ᵐ x, ∀ᶠ j in atTop, f j x = F x := by
    filter_upwards [smooth_full hr₁ w] with x hx
    by_cases hz : x ∈ W l
    · have hx' := hx hz
      filter_upwards [G.regular_eq 0 w.target hx'.2] with j hj
      unfold f F
      rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      change φ x * liouville ((Physical.regular hr₁ 0 (G.truncate j)).val.val w.target x + A x) = _
      rw [hj,K.N.metrics.limit_eq 0 K.height _ hx'.2]
      rfl
    filter_upwards with j
    exact (Set.indicator_of_notMem hz _).trans (Set.indicator_of_notMem hz _).symm
  have hl : ∀ᵐ x, Tendsto (fun j => f j x) atTop (𝓝 (F x)) :=
    he.mono fun _ hx => tendsto_const_nhds.congr' (hx.mono fun _ hy => hy.symm)
  refine ⟨fun j => (hb.const_mul |c|).mono' (hm j) (hle j),
    (hb.const_mul |c|).mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,
    tendsto_integral_of_dominated_convergence _ hm (hb.const_mul |c|) hle hl⟩
  filter_upwards [he,ae_all_iff.mpr hle] with x hx hx'
  obtain ⟨j,hj⟩ := hx.exists
  change ‖F x‖ ≤ |c| * b x
  rw [← hj]
  exact hx' j

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
