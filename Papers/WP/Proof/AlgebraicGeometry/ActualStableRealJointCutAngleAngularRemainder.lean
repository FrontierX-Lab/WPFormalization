import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAnglePhaseGauge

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



local notation "s₀" e:max => OpenSmoothChartArrows.source (Y₀) e
local notation "t₀" e:max => OpenSmoothChartArrows.target (Y₀) e
local notation "a₀" e:max => OpenSmoothChartArrows.arrow (Y₀) e
local notation "d₁" e:max x:max => fderiv ℝ (a₀ e) x

def localRemainder (p : K.PhasePatch i) (ε G : ℝ) (y v : V) :=
  p.weight y * realChernCoefficient ((localized hr t ε).localForm i y ![v]) +
    (G - p.shift y) * fderiv ℝ p.weight y v

theorem patch_remainder (p : K.PhasePatch i) (ε G : ℝ) (hx : x ∈ interior hr i)
    (hy : x ∈ p.domain) (v : V) :
    K.patchAngle p x ![v] - p.weight x * collisionAngular hr t ε i x ![v] -
        fderiv ℝ (K.shiftMass p) x v + G * fderiv ℝ p.weight x v =
      K.localRemainder p ε G x v := by
  have hw := (K.patch_smooth p hx).differentiableAt one_ne_zero
  have hs := K.shift_smooth p hx hy
  have hd := (hw.hasFDerivAt.mul (hs.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [localRemainder,patchAngle,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    liftedAngle_eq hr t i p.shift ε hx hs v,show K.shiftMass p = p.weight * p.shift from rfl,hd]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem branch_remainder (p : K.PhasePatch i) (ε G : ℝ) (e : Arrow S₀)
    (hs : s₀ e = j) (ht : t₀ e = i) (hx : x ∈ (Y₀).overlap e) (hy : x ∈ interior hr j)
    (hd : (a₀ e) x ∈ p.domain) (v : V) :
    (K.patchAngle p ((a₀ e) x)).compContinuousLinearMap (d₁ e x) ![v] -
      p.weight ((a₀ e) x) * collisionAngular hr t ε j x ![v] -
      fderiv ℝ (K.shiftMass p ∘ (a₀ e)) x v + G * fderiv ℝ (p.weight ∘ (a₀ e)) x v =
      K.localRemainder p ε G ((a₀ e) x) ((d₁ e x) v) := by
  subst j i
  have h := (interior_on_arrow hr e x hx).mp hy
  have he := (((Y₀).smooth e).contDiffAt (((Y₀).overlapOpen _).mem_nhds hx)).differentiableAt
    (by simp)
  rw [collisionAngular_overlap hr t ε e hx (section_nonzero hr t _ hy.1 hy.2.2),
    fderiv_comp x ((K.shiftMass_smooth p h).differentiableAt one_ne_zero) he,
    fderiv_comp x ((K.patch_smooth p h).differentiableAt one_ne_zero) he]
  have hh : (d₁ e x) ∘ ![v] = ![(d₁ e x) v] := by funext l; fin_cases l; rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,hh]
  exact K.patch_remainder p ε G h hd _

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
