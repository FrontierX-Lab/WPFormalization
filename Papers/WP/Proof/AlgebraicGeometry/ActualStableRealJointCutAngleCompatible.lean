import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleJoin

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


variable (S : K.PatchList) (k : ℕ) (b : ℝ)

theorem joined_compatible :
    CompatibleOn (Y₀) (K.collar S) (K.joined S k b) ∧
    CompatibleOn (Y₀) (K.collar S) (K.joinedBend S k b) := by
  constructor
  · intro e y hy hm
    unfold joined
    rw [K.blend_change k b e y hy hm.1.1,K.strip_fields.1 e y hy hm.1,
      (K.unit_compatible S).1 e y hy hm.2]
    rfl
  intro e y hy hm
  have hf : K.blendWeight k b ((Y₀).source e) =ᶠ[𝓝 y]
      K.blendWeight k b ((Y₀).target e) ∘ (Y₀).arrow e := by
    filter_upwards [((Y₀).overlapOpen e).eventually_mem hy,
      (K.strip_open _).eventually_mem hm.1] with z hz hz'
    exact K.blend_change k b e z hz hz'.1
  have hg := (K.blend_smooth k b ((K.strip_change e y hy).mp hm.1)).differentiableAt one_ne_zero
  have hj := (((Y₀).smooth e).contDiffAt (((Y₀).overlapOpen e).mem_nhds hy)).differentiableAt
    (by simp)
  unfold joinedBend
  rw [hf.fderiv_eq,fderiv_comp y hg hj,K.blend_change k b e y hy hm.1.1,
    K.strip_fields.1 e y hy hm.1,K.strip_fields.2 e y hy hm.1,
    (K.unit_compatible S).1 e y hy hm.2,(K.unit_compatible S).2 e y hy hm.2,blend_pull]

theorem joined_level_compatible (c : ℝ) :
    CompatibleOn (Y₀) (K.collar S) (K.joinedLevel S k b c) := by
  intro e y hy hm
  have hf : K.moment ((Y₀).source e) =ᶠ[𝓝 y] K.moment ((Y₀).target e) ∘ (Y₀).arrow e := by
    filter_upwards [((Y₀).overlapOpen e).eventually_mem hy,
      (K.strip_open _).eventually_mem hm.1] with z hz hz' using K.moment_change e z hz hz'.1
  have hg := (K.strip_smooth _ ((K.strip_change e y hy).mp hm.1)).differentiableAt one_ne_zero
  have hj := (((Y₀).smooth e).contDiffAt (((Y₀).overlapOpen e).mem_nhds hy)).differentiableAt
    (by simp)
  unfold joinedLevel frozen
  rw [hf.fderiv_eq,fderiv_comp y hg hj,K.moment_change e y hy hm.1.1,
    scalar_compatible hr K.N K.height e y hy hm.1.1,(K.joined_compatible S k b).2 e y hy hm,
    (K.joined_compatible S k b).1 e y hy hm,level_change]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
