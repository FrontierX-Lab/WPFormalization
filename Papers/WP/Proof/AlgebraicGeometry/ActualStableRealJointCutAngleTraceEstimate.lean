import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleUnitRemainder
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnsAll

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

def regularAngle (p : K.PhasePatch i) (ε : ℝ) (y v : V) :=
  p.weight y * realChernCoefficient ((localized hr t ε).localForm i y ![v])

variable (S : K.PatchList)

theorem trace_estimate (hK : ActualReflection hr₁ K.J)
    (hS : ∀ l, ∀ q ∈ S l, q.CenteredPatch) (p : K.PhasePatch i) (hp : p.CenteredPatch)
    {u : ℝ} (hu : 0 < u) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (j : J₀) (x : V), x ∈ interior hr j →
      K.moment j x < r → 0 < K.weightTotal S j x → ∀ ε,
      ∃ (J : Type) (_ : Fintype J) (e : J → Arrow S₀),
        (∀ l, s₀ (e l) = j ∧ t₀ (e l) = i ∧ x ∈ (Y₀).overlap (e l) ∧
          (a₀ (e l)) x ∈ p.domain ∧ (a₀ (e l)) x ∈ interior hr i) ∧
        ∀ v, |K.traceRemainder p ε (K.globalShift S j x) j x v -
          ∑ l, K.regularAngle p ε ((a₀ (e l)) x) ((d₁ (e l) x) v)| ≤
            u * ∑ l, |fderiv ℝ p.weight ((a₀ (e l)) x) ((d₁ (e l) x) v)| := by
  filter_upwards [K.absolute_shift hK p hp S hS hu] with r hr' j x hx hm hw ε
  obtain ⟨J,hJ,e,h,he⟩ := K.trace_remainder p hx ε (K.globalShift S j x)
  refine ⟨J,hJ,e,h,fun v => ?_⟩
  rw [he,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  obtain ⟨hs,ht,ho,hd,hi⟩ := h l
  have hs' : ∀ e : Arrow S₀, s₀ e = j → t₀ e = i → x ∈ (Y₀).overlap e →
      (a₀ e) x ∈ p.domain → (a₀ e) x ∈ interior hr i →
      |K.globalShift S j x - p.shift ((a₀ e) x)| ≤ u := by
    intro f hf hf' hf'' hd' hi'
    subst hf hf'
    rw [K.globalShift_change S f hf'']
    exact (hr' _ hd' hi' ((K.moment_change f x hf'' hx).symm.trans_lt hm)
      (hw.trans_eq (K.weightTotal_change S f hf''))).le
  rw [localRemainder,regularAngle,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hs' _ hs ht ho hd hi) (abs_nonneg _)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
