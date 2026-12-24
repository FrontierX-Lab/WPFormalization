import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleNested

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


def collar (S : K.PatchList) (i : J₀) := K.strip i ∩ K.unitRegion S i

theorem collar_open (S : K.PatchList) (i : J₀) : IsOpen (K.collar S i) :=
  (K.strip_open i).inter (K.unit_open S i)

theorem collar_change (S : K.PatchList) (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e) :
    x ∈ K.collar S ((Y₀).source e) ↔ (Y₀).arrow e x ∈ K.collar S ((Y₀).target e) :=
  and_congr (K.strip_change e x hx) (K.unit_change S e x hx)

def blendWeight (k : ℕ) (b : ℝ) (i : J₀) (y : V) :=
  (1 - rise b (K.moment i y)) * K.barrier k i y

theorem blend_smooth (k : ℕ) (b : ℝ) (hx : x ∈ K.strip i) :
    ContDiffAt ℝ 1 (K.blendWeight k b i) x := by
  have hb := (K.shield_regular (shieldSize_bounds k).1
    ((shieldSize_bounds k).2.trans (by norm_num)) i hx.1).1
  exact (contDiffAt_const.sub ((rise_smooth b).contDiffAt.comp x (K.strip_smooth i hx))).mul hb

theorem blend_change (k : ℕ) (b : ℝ) (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e)
    (hy : x ∈ interior hr ((Y₀).source e)) :
    K.blendWeight k b ((Y₀).source e) x =
      K.blendWeight k b ((Y₀).target e) ((Y₀).arrow e x) := by
  unfold blendWeight barrier
  rw [K.moment_change e x hx hy,K.shield_change _ e x hx hy]

theorem blend_speed (k : ℕ) (b : ℝ) (hx : x ∈ K.strip i) (hn : liouville (Ω₁ i x) ≠ 0)
    {u : V} (hQ : ∀ v, (Ω₁ i x) ![u, v] = -fderiv ℝ (K.moment i) x v) :
    fderiv ℝ (K.blendWeight k b i) x u = 0 := by
  have hm := (K.strip_smooth i hx).differentiableAt one_ne_zero
  have hb : DifferentiableAt ℝ (K.barrier k i) x :=
    ((K.shield_regular (shieldSize_bounds k).1
      ((shieldSize_bounds k).2.trans (by norm_num)) i hx.1).1).differentiableAt one_ne_zero
  have hs := ((rise_smooth b).differentiable one_ne_zero (K.moment i x)).hasDerivAt
  have hf := ((hs.comp_hasFDerivAt x hm.hasFDerivAt).const_sub 1).mul hb.hasFDerivAt
  have hz : fderiv ℝ (K.moment i) x u = 0 := by
    have h := swap_pair (Ω₁ i x) u u
    rw [hQ] at h
    linarith
  unfold blendWeight
  rw [show fderiv ℝ (fun y => (1 - rise b (K.moment i y)) * K.barrier k i y) x = _
    from hf.fderiv]
  simp [K.shield_direction hx hn hQ k,hz]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
