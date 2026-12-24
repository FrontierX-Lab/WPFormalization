import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiDelta

/-! Uniform comparison between the global shift and each local correction. -/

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

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}

theorem globalShift_delta (hK : ActualReflection hr₁ K.J)
    (hreturn : TurnsNearAll hr t) (hx : x ∈ (Y₀).chart i)
    (hz : (sectionAt hr t).coord i x = 0) (p : K.PhasePatch i) (hp : p.CenteredPatch)
    (S : K.PatchList) (hS : ∀ l, ∀ q ∈ S l, q.CenteredPatch) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, y ∈ interior hr i → y ∈ p.domain → 0 < K.weightTotal S i y →
      |K.globalShift S i y - p.shift y| ≤ δ := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ l, ∀ q ∈ S l, y ∈ interior hr i → y ∈ p.domain →
      |K.traceShift q i y - K.traceWeight q i y * p.shift y| ≤ K.traceWeight q i y * δ :=
    eventually_all.mpr fun l => (eventually_all_finset (S l)).mpr fun q hq =>
      K.traceShift_delta hK hreturn hx hz p q hp (hS l q hq) hδ
  filter_upwards [hh] with y hy hu hd hw
  rw [globalShift,div_sub' hw.ne',abs_div,abs_of_pos hw,div_le_iff₀ hw,
    mul_comm δ,weightTotal,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum fun q hq => hy l q hq hu hd

theorem globalShift_uniform (hK : ActualReflection hr₁ K.J)
    (hreturn : TurnsNearAll hr t) (p : K.PhasePatch i) (hp : p.CenteredPatch)
    (S : K.PatchList) (hS : ∀ l, ∀ q ∈ S l, q.CenteredPatch) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ p.domain, y ∈ interior hr i → K.moment i y < ε →
      0 < K.weightTotal S i y → |K.globalShift S i y - p.shift y| < δ := by
  let D := {y | y ∈ p.domain ∧ y ∈ interior hr i ∧ 0 < K.weightTotal S i y}
  have hh := compact_small (a := δ) (S := D) p.compact (K.moment i)
    (fun y => |K.globalShift S i y - p.shift y|) (by
      intro x hx
      by_cases hz : (sectionAt hr t).coord i x = 0
      · left
        have hc := K.globalShift_delta hK hreturn (p.inside hx) hz p hp S hS (half_pos hδ)
        filter_upwards [hc.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hd
        exact (hy hd.2.1 hd.1 hd.2.2).trans_lt (half_lt_self hδ)
      obtain ⟨r,hr',hh⟩ := away_pair hr (sectionFN (F₁) K.waist) K.O K.J K.reads i
        (x := x) (p.inside hx) t hz
      exact Or.inr ⟨r,hr',hh.filter_mono (nhdsWithin_mono _ (fun _ h => h.2.1.2))⟩)
  filter_upwards [hh] with ε he y hy hs hm hw
  exact he y (p.small hy) ⟨hy,hs,hw⟩ hm

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
