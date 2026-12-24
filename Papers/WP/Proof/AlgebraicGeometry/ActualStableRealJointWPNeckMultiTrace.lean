import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShiftMass

/-! Compatible real averages of the shift, on the same sheets as the total weight. -/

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

def traceShift (p : K.PhasePatch i) := sheetSum hr i (tsupport p.weight) (K.shiftMass p)

theorem traceShift_change (p : K.PhasePatch i) (e : Arrow S₀)
    (hx : x ∈ (Y₀).overlap e) :
    K.traceShift p ((Y₀).source e) x =
      K.traceShift p ((Y₀).target e) ((Y₀).arrow e x) :=
  sheetSum_compatible hr i _ (K.weight_inside p) _ e x hx

theorem traceShift_local (p : K.PhasePatch i) (j : J₀)
    (hx : x ∈ (Y₀).chart j) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Arrow S₀),
      (∀ k, (Y₀).source (e k) = j ∧ (Y₀).target (e k) = i ∧
        x ∈ (Y₀).overlap (e k) ∧ (Y₀).arrow (e k) x ∈ p.domain) ∧
      ∀ᶠ y in 𝓝 x, (∀ k, y ∈ (Y₀).overlap (e k) ∧ (Y₀).arrow (e k) y ∈ p.domain) ∧
        K.traceWeight p j y = ∑ k, p.weight ((Y₀).arrow (e k) y) ∧
        K.traceShift p j y = ∑ k, K.shiftMass p ((Y₀).arrow (e k) y) := by
  obtain ⟨J,hJ,e,h,he⟩ := sheetSum_local hr i _ (K.weight_compact p) (K.weight_inside p) j x hx
  have hd : ∀ᶠ y in 𝓝 x, ∀ k, (Y₀).arrow (e k) y ∈ p.domain := by
    refine eventually_all.mpr fun k => ?_
    obtain ⟨_,_,ho,hp⟩ := h k
    exact (((Y₀).smooth (e k)).continuousOn.continuousAt
      (((Y₀).overlapOpen _).mem_nhds ho)).eventually (p.isOpen.eventually_mem (p.covered hp))
  refine ⟨J,hJ,e,?_,?_⟩
  · intro k
    obtain ⟨hs,ht,ho,hp⟩ := h k
    exact ⟨hs,ht,ho,p.covered hp⟩
  filter_upwards [he,hd] with y hy hy'
  refine ⟨fun k => ⟨hy.1 k,hy' k⟩,hy.2 p.weight (fun _ h => subset_tsupport _ h),?_⟩
  apply hy.2
  intro z hz
  exact subset_tsupport p.weight (left_ne_zero_of_mul hz)

theorem traceShift_smooth (p : K.PhasePatch i) (j : J₀)
    (hx : x ∈ interior hr j) :
    ContDiffAt ℝ 1 (K.traceShift p j) x := by
  obtain ⟨J,hJ,e,h,he⟩ := K.traceShift_local p j hx.1
  refine ContDiffAt.congr_of_eventuallyEq ?_ (he.mono fun _ hy => hy.2.2)
  refine ContDiffAt.sum fun k _ => ?_
  obtain ⟨hs,ht,ho,_⟩ := h k
  have hm := (interior_on_arrow hr (e k) x ho).mp (hs.symm ▸ hx)
  rw [ht] at hm
  exact (K.shiftMass_smooth p hm).comp x ((((Y₀).smooth (e k)).contDiffAt
    (((Y₀).overlapOpen _).mem_nhds ho)).of_le (by simp))

def globalShift (S : K.PatchList) (j : J₀) (x : V) : ℝ :=
  (∑ l, ∑ p ∈ S l, K.traceShift p j x) / K.weightTotal S j x

theorem globalShift_change (S : K.PatchList) (e : Arrow S₀)
    (hx : x ∈ (Y₀).overlap e) :
    K.globalShift S ((Y₀).source e) x =
      K.globalShift S ((Y₀).target e) ((Y₀).arrow e x) := by
  rw [globalShift,globalShift,K.weightTotal_change S e hx]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun p _ => K.traceShift_change p e hx)

theorem globalShift_smooth (S : K.PatchList) (hx : x ∈ K.unitRegion S j) :
    ContDiffAt ℝ 1 (K.globalShift S j) x := by
  have h : ContDiffAt ℝ 1 (fun y => ∑ l, ∑ p ∈ S l, K.traceShift p j y) x :=
    ContDiffAt.sum fun _ _ => ContDiffAt.sum fun p _ => K.traceShift_smooth p j hx.1
  exact h.div (K.weightTotal_smooth S j hx.1) hx.2

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
