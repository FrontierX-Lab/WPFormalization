import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleJointTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleAngularRemainder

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

def traceRemainder (p : K.PhasePatch i) (ε G : ℝ) (j : J₀) (x v : V) :=
  K.traceAngle p j x ![v] - K.traceWeight p j x * collisionAngular hr t ε j x ![v] -
    fderiv ℝ (K.traceShift p j) x v + G * fderiv ℝ (K.traceWeight p j) x v

theorem trace_remainder (p : K.PhasePatch i) (hx : x ∈ interior hr j) (ε G : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Arrow S₀),
      (∀ l, s₀ (e l) = j ∧ t₀ (e l) = i ∧ x ∈ (Y₀).overlap (e l) ∧
        (a₀ (e l)) x ∈ p.domain ∧ (a₀ (e l)) x ∈ interior hr i) ∧
      ∀ v, K.traceRemainder p ε G j x v =
        ∑ l, K.localRemainder p ε G ((a₀ (e l)) x) ((d₁ (e l) x) v) := by
  obtain ⟨J,hJ,e,h,hw,hs,ha⟩ := K.trace_joint p hx
  refine ⟨J,hJ,e,h,fun v => ?_⟩
  have hd (l : J) := (((Y₀).smooth (e l)).contDiffAt
    (((Y₀).overlapOpen _).mem_nhds (h l).2.2.1)).differentiableAt (by simp)
  let w := fun l => p.weight ∘ (a₀ (e l))
  let u := fun l => K.shiftMass p ∘ (a₀ (e l))
  have h₁ : HasFDerivAt (fun y => ∑ l, w l y) (∑ l, fderiv ℝ (w l) x) x :=
    HasFDerivAt.fun_sum fun l _ => (((K.patch_smooth p (h l).2.2.2.2).differentiableAt
      one_ne_zero).comp x (hd l)).hasFDerivAt
  have h₂ : HasFDerivAt (fun y => ∑ l, u l y) (∑ l, fderiv ℝ (u l) x) x :=
    HasFDerivAt.fun_sum fun l _ => (((K.shiftMass_smooth p (h l).2.2.2.2).differentiableAt
      one_ne_zero).comp x (hd l)).hasFDerivAt
  rw [traceRemainder,ha,hs.fderiv_eq,hw.fderiv_eq,hw.self_of_nhds]
  change (∑ l, (K.patchAngle p ((a₀ (e l)) x)).compContinuousLinearMap (d₁ (e l) x)) ![v] -
    _ - fderiv ℝ (fun y => ∑ l, u l y) x v + G * fderiv ℝ (fun y => ∑ l, w l y) x v = _
  rw [h₁.fderiv,h₂.fderiv]
  simp only [ContinuousAlternatingMap.sum_apply,_root_.sum_apply,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ =>
    K.branch_remainder p ε G (e l) (h l).1 (h l).2.1 (h l).2.2.1 hx (h l).2.2.2.1 v

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
