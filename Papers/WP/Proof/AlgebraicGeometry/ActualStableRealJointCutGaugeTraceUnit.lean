import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeTraceTotal

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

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

open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))


variable {i : Index (families (stable_succ hr))} {x τ : RealModel (WP.dimension g (n + 1))}

open Cycles

local notation "s₀" e:max => OpenSmoothChartArrows.source (Y₀) e
local notation "t₀" e:max => OpenSmoothChartArrows.target (Y₀) e
local notation "a₀" e:max => OpenSmoothChartArrows.arrow (Y₀) e
local notation "d₁" e:max x:max => fderiv ℝ (a₀ e) x

theorem total_direction (S : K.PatchList) (hx : x ∈ K.strip i)
    (hn : liouville (Ω₁ i x) ≠ 0)
    (ht : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    K.angleTotal S i x ![τ] = K.weightTotal S i x ∧ fderiv ℝ (K.weightTotal S i) x τ = 0 ∧
    ∀ v, K.bendTotal S i x ![τ, v] = -fderiv ℝ (K.weightTotal S i) x v := by
  have hd : HasFDerivAt (K.weightTotal S i)
      (∑ l, ∑ p ∈ S l, fderiv ℝ (K.traceWeight p i) x) x :=
    HasFDerivAt.fun_sum fun _ _ => HasFDerivAt.fun_sum
      fun p _ => ((K.trace_smooth p i hx.1).differentiableAt one_ne_zero).hasFDerivAt
  rw [hd.fderiv]
  simp only [angleTotal,bendTotal,weightTotal,Finset.sum_apply,ContinuousAlternatingMap.sum_apply,
    _root_.sum_apply,← Finset.sum_neg_distrib]
  constructor
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun p _ =>
      (K.trace_direction p i hx hn ht).1
  constructor
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun p _ =>
      (K.trace_direction p i hx hn ht).2.1
  intro v
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun p _ =>
    (K.trace_direction p i hx hn ht).2.2 v

def unitAngle (S : K.PatchList) (i : J₀) :=
  divideAngle (K.weightTotal S i) (K.angleTotal S i)

def unitBend (S : K.PatchList) (i : J₀) :=
  divideBend (K.weightTotal S i) (K.angleTotal S i) (K.bendTotal S i)

theorem unit_pair (S : K.PatchList) (hx : x ∈ interior hr i)
    (hu : K.weightTotal S i x ≠ 0) :
    Differentials (K.unitAngle S i) (K.unitBend S i) x :=
  divide_pair (K.weightTotal_smooth S i hx) hu (K.total_pair S hx)

theorem unit_direction (S : K.PatchList) (hx : x ∈ K.strip i)
    (hu : K.weightTotal S i x ≠ 0) (hn : liouville (Ω₁ i x) ≠ 0)
    (ht : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    K.unitAngle S i x ![τ] = 1 ∧ ∀ v, K.unitBend S i x ![τ, v] = 0 := by
  obtain ⟨hα,hτ,hA⟩ := K.total_direction S hx hn ht
  exact divide_turn (K.weightTotal_smooth S i hx.1) hu hα hτ hA

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
