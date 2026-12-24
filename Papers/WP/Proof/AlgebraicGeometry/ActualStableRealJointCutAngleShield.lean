import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleBlend

/-! Compare the angular term of the level integral on the whole physical annulus. -/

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


theorem shield_direction (hx : x ∈ K.strip i) (hn : liouville (Ω₁ i x) ≠ 0)
    {u : V} (hQ : ∀ v, (Ω₁ i x) ![u, v] = -fderiv ℝ (K.moment i) x v)
    (k : ℕ) : fderiv ℝ (K.barrier k i) x u = 0 := by
  obtain ⟨m,hm,he⟩ := chart_lift hr K.waist K.J K.O K.plots i x hx.1.2
  let U : Set (V →L[ℝ] ℝ) := {l | l u = 0}
  suffices ∀ w : Outside.curves (P₁) 0 t.succ, Outside.distance (m x) w.val ≤ 1 / 8 →
      fderiv ℝ (Lw m w) x ∈ U by
    have hs := K.shield_span (shieldSize_bounds k).1 (shieldSize_bounds k).2 i hm he U this
    let A : Submodule ℝ (V →L[ℝ] ℝ) :=
      { carrier := U
        add_mem' := by
          intro l l' hl hl'
          exact (show (l + l') u = 0 by rw [_root_.add_apply, show l u = 0 from hl,
            show l' u = 0 from hl',add_zero])
        zero_mem' := rfl
        smul_mem' := by
          intro b l hl
          exact (show (b • l) u = 0 by rw [_root_.smul_apply,show l u = 0 from hl,smul_zero]) }
    exact (Submodule.span_le.mpr (show U ⊆ A from fun _ h => h)) hs
  intro w hw
  obtain ⟨D,B,j,l,hc,hb,hj,hl,_⟩ := K.second_waist i hx.1.2 hm he (K.strip_active i hx) w hw
  obtain ⟨τ,_,_,hΩ,ht⟩ := common_lift hr₁ B hc _ hb hn l (Lw m w)
    (EventuallyEq.of_eq hl)
  have hm' : fderiv ℝ (K.moment i) x τ = 0 := by
    have hd := (ht D B l hc hb (EventuallyEq.of_eq hl)).1 j
    rw [cuff_derivative B m j (hc.differentiableAt one_ne_zero),split_length] at hd
    rw [hj.fderiv_eq,fderiv_comp x (moment_deriv j _).differentiableAt
      (hc.differentiableAt one_ne_zero),(moment_deriv j _).fderiv,
      ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.proj_apply,hd,smul_zero]
  have hz := swap_pair (Ω₁ i x) τ u
  rw [hΩ,hQ,hm',neg_zero,neg_zero,neg_eq_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Outside.distance_pos (m x) w).ne'

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
