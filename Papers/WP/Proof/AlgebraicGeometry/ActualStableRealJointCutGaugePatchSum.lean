import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePatchWeight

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

def angleSum (S : Finset (K.PhasePatch i)) := ∑ p ∈ S, K.patchAngle p
def curvatureSum (S : Finset (K.PhasePatch i)) := ∑ p ∈ S, K.patchCurvature p

theorem sum_pair (S : Finset (K.PhasePatch i)) (hx : x ∈ interior hr i) :
    Differentials (K.angleSum S) (K.curvatureSum S) x :=
  Differentials.sum (fun p _ => K.patch_pair p hx)

theorem sum_smooth (S : Finset (K.PhasePatch i)) (hx : x ∈ interior hr i) :
    ContDiffAt ℝ 1 (K.patchSum S) x :=
  ContDiffAt.sum (fun p _ => K.patch_smooth p hx)

theorem sum_direction (S : Finset (K.PhasePatch i)) (hx : x ∈ interior hr i)
    (hn : liouville (Ω₁ i x) ≠ 0)
    (ht : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    K.angleSum S x ![τ] = K.patchSum S x ∧ fderiv ℝ (K.patchSum S) x τ = 0 ∧
    ∀ v, K.curvatureSum S x ![τ, v] = -fderiv ℝ (K.patchSum S) x v := by
  have hd : HasFDerivAt (K.patchSum S) (∑ p ∈ S, fderiv ℝ p.weight x) x :=
    HasFDerivAt.fun_sum
      (fun p _ => ((K.patch_smooth p hx).differentiableAt one_ne_zero).hasFDerivAt)
  rw [hd.fderiv]
  constructor
  · simp only [angleSum,Finset.sum_apply,ContinuousAlternatingMap.sum_apply,patchSum]
    exact Finset.sum_congr rfl fun p _ => (K.patch_contraction p hx hn ht).1
  constructor
  · rw [_root_.sum_apply]
    exact Finset.sum_eq_zero fun p _ => K.patch_speed p hx hn ht
  intro v
  simp only [curvatureSum,Finset.sum_apply,ContinuousAlternatingMap.sum_apply,
    _root_.sum_apply,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => (K.patch_contraction p hx hn ht).2 v

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
