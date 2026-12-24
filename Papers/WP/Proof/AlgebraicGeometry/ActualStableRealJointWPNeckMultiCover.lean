import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiCompact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripChange

/-! One finite family of centered phases covers the full small-moment region. -/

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


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

theorem weightTotal_cover_nodes (hK : ActualReflection hr₁ K.J)
    (hreturn : TurnsNearAll hr t) :
    ∃ S : K.PatchList, (∀ l, ∀ p ∈ S l, p.CenteredPatch) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (i : J₀) (y : V), y ∈ interior hr i →
        K.moment i y < ε → 1 / 2 < K.weightTotal S i y := by
  choose S hc hS using fun l : b₀ =>
    K.centered_band_nodes hK hreturn (i₀ l) _ ((V₀).piece l).compactReal
      (fun _ h => ((V₀).piece l).inside h)
  refine ⟨S,hc,?_⟩
  filter_upwards [eventually_all.mpr hS] with ε hε i y hy hm
  have hy' : c₁ y ∈ (source hr i).coordinates.domain := hy.1
  obtain ⟨l,u,_⟩ := (V₀).covers i _ hy'
  let v := (V₀).piece l
  let e := branchArrow S₀ i v hy' (toFibre S₀ hy' v.inside u)
  have he : y ∈ (Y₀).overlap e := e.branch.center
  have hw : (Y₀).arrow e y ∈ v.realSupport := by
    change c₁ ((Y₀).arrow e y) ∈ v.support
    have hz : (Y₀).arrow e y = c₂ u.1.val := congrArg (c₂) e.branch.maps_center
    rw [hz,ContinuousLinearEquiv.apply_symm_apply]
    exact u.1.property
  have hv := (interior_on_arrow hr e y he).mp hy
  have hm' : K.moment v.target ((Y₀).arrow e y) < ε :=
    (K.moment_change e y he hy).symm.trans_lt hm
  exact ((hε l _ hw hv hm').trans_le (K.weightTotal_ge S l _)).trans_eq
    (K.weightTotal_change S e he).symm

theorem unit_strip_nodes (hK : ActualReflection hr₁ K.J)
    (hreturn : TurnsNearAll hr t) :
    ∃ (S : K.PatchList) (r : ℝ), (∀ l, ∀ p ∈ S l, p.CenteredPatch) ∧
      0 < r ∧ r ≤ a / 2 ∧
      (∀ (i : J₀) (y : V), y ∈ interior hr i → K.moment i y < r →
        1 / 2 < K.weightTotal S i y ∧ y ∈ K.unitRegion S i ∧ y ∈ K.strip i) ∧
      CompatibleOn (Y₀) (K.unitRegion S) (K.unitAngle S) ∧
      CompatibleOn (Y₀) (K.unitRegion S) (K.unitBend S) := by
  obtain ⟨S,hc,hs⟩ := K.weightTotal_cover_nodes hK hreturn
  obtain ⟨ε,he,hε⟩ := (hs.and self_mem_nhdsWithin).exists
  have hp := K.positive
  refine ⟨S,min ε (a / 2),hc,lt_min hε (half_pos hp),min_le_right _ _,?_,K.unit_compatible S⟩
  intro i y hy hm
  have hw := he i y hy (lt_min_iff.mp hm).1
  exact ⟨hw,⟨hy,(lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hw).ne'⟩,hy,(lt_min_iff.mp hm).2⟩

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
