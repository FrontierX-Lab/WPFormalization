import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePatchForm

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

def patchAngle (p : K.PhasePatch i) (y : V) :=
  p.weight y • liftedAngle hr t i p.shift y

def patchCurvature (p : K.PhasePatch i) (y : V) :=
  realModelOneWedge (fderiv ℝ p.weight y) (liftedAngle hr t i p.shift y)

theorem patch_pair (p : K.PhasePatch i) (hx : x ∈ interior hr i) :
    Differentials (K.patchAngle p) (K.patchCurvature p) x := by
  by_cases hy : x ∈ p.domain
  · refine ((K.patch_closed p hx hy).smul (K.patch_smooth p hx)).congr EventuallyEq.rfl ?_
    filter_upwards with y
    rw [Pi.zero_apply,smul_zero,add_zero]
    rfl
  have hz : p.weight =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@p.covered x) hy)
  refine Differentials.zero.congr ?_ ?_
  · filter_upwards [hz] with y he
    rw [patchAngle,he,Pi.zero_apply,zero_smul]
    rfl
  filter_upwards [eventually_eventually_nhds.mpr hz] with y he
  rw [patchCurvature,EventuallyEq.fderiv_eq he,fderiv_zero,Pi.zero_apply,one_zero]
  rfl

theorem patch_contraction (p : K.PhasePatch i) (hx : x ∈ interior hr i)
    (hn : liouville (Ω₁ i x) ≠ 0)
    (ht : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    K.patchAngle p x ![τ] = p.weight x ∧
    ∀ v, K.patchCurvature p x ![τ, v] = -fderiv ℝ p.weight x v := by
  by_cases hy : x ∈ p.domain
  · have hw := K.patch_unit p hx hy hn ht
    constructor
    · rw [patchAngle,ContinuousAlternatingMap.smul_apply,hw,smul_eq_mul,mul_one]
    intro v
    rw [patchCurvature,realModelOneWedge_apply,Fin.sum_univ_two]
    have h₀ : (0 : Fin 2).removeNth ![τ,v] = ![v] := by funext j; fin_cases j; rfl
    have h₁ : (1 : Fin 2).removeNth ![τ,v] = ![τ] := by funext j; fin_cases j; rfl
    simp [h₀,h₁,hw,K.patch_speed p hx hn ht]
  have hz : p.weight =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@p.covered x) hy)
  simp [patchAngle,patchCurvature,hz.fderiv_eq,hz.self_of_nhds,one_zero]

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
