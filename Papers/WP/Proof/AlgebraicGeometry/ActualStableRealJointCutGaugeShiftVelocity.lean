import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShiftMass

/-! The angle from the averaged real correction still records unit twist speed. -/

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

variable {i : Index (families (stable_succ hr))} {x τ : RealModel (WP.dimension g (n + 1))}

theorem shiftMean_speed (S : Finset (K.PhasePatch i)) (hx : x ∈ interior hr i)
    (hp : 0 < K.patchSum S x) (hn : liouville (Ω₁ i x) ≠ 0)
    (ht : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z)
    (c : ℝ) (hc : ∀ p ∈ S, x ∈ p.domain → fderiv ℝ p.shift x τ = c) :
    fderiv ℝ (K.shiftMean S) x τ = c := by
  have he : (fun y => K.patchSum S y * K.shiftMean S y) =ᶠ[𝓝 x]
      (fun y => ∑ p ∈ S, K.shiftMass p y) := by
    filter_upwards [(K.sum_smooth S hx).continuousAt.eventually (lt_mem_nhds hp)] with y hy
    rw [shiftMean,mul_div_cancel₀ _ hy.ne']
    rfl
  have hd : HasFDerivAt (fun y => ∑ p ∈ S, K.shiftMass p y)
      (∑ p ∈ S, fderiv ℝ (K.shiftMass p) x) x :=
    HasFDerivAt.fun_sum
      (fun p _ => ((K.shiftMass_smooth p hx).differentiableAt one_ne_zero).hasFDerivAt)
  have ha := DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜 := ℝ) he) τ
  rw [fderiv_fun_mul ((K.sum_smooth S hx).differentiableAt one_ne_zero)
      ((K.shiftMean_smooth S hx hp).differentiableAt one_ne_zero),
    hd.fderiv,_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,(K.sum_direction S hx hn ht).2.1,smul_zero,add_zero,
    smul_eq_mul,_root_.sum_apply] at ha
  apply mul_left_cancel₀ hp.ne'
  rw [ha,patchSum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun p h => K.shiftMass_speed p hx hn ht c (hc p h)

theorem shiftMean_unit (S : Finset (K.PhasePatch i)) (hx : x ∈ interior hr i)
    (hp : 0 < K.patchSum S x) (hn : liouville (Ω₁ i x) ≠ 0)
    (ht : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    liftedAngle hr t i (K.shiftMean S) x ![τ] = 1 := by
  rw [liftedAngle_eq hr t i _ 0 hx (K.shiftMean_smooth S hx hp)]
  apply eq_sub_iff_add_eq'.mp
  apply K.shiftMean_speed S hx hp hn ht
  intro p _ hy
  have h := K.patch_unit p hx hy hn ht
  rw [liftedAngle_eq hr t i _ 0 hx (K.shift_smooth p hx hy)] at h
  exact eq_sub_iff_add_eq'.mpr h

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
