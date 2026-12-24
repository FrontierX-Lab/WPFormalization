import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleLevel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleExchange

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


variable (S : K.PatchList) (k : ℕ)

local notation "W₁" => FiniteCover.tracePartition S₀ V₀

def innerBend (i : J₀) (x : V) :=
  blendTwo (K.connection i x) (K.unitAngle S i x) (K.bending i x) (K.unitBend S i x)
    (K.barrier k i x) (fderiv ℝ (K.barrier k i) x)

def innerRing (j : ℕ) (s : ℝ) (l : b₀) (y : V) :=
  deriv (rise s) (K.momentAt l y) * (K.collar S (i₀ l)).indicator
    (fun z => (W₁).weight l z * K.barrier j (i₀ l) z *
      flux ((Ω₁ (i₀ l) z) - K.momentAt l z • K.innerBend S k (i₀ l) z)
        (a • K.innerBend S k (i₀ l) z) (K.unitAngle S (i₀ l) z)
        (fderiv ℝ (K.moment (i₀ l)) z)) y

theorem inner_bend_eq {b : ℝ} (hb : 0 < b) (hx : x ∈ K.strip i) (hm : K.moment i x < b) :
    K.joinedBend S k b i x = K.innerBend S k i x := by
  have he : K.blendWeight k b i =ᶠ[𝓝 x] K.barrier k i := by
    filter_upwards [(K.strip_smooth i hx).continuousAt.eventually (gt_mem_nhds hm)] with y hy
    rw [blendWeight, rise_left hb (le_of_lt hy),sub_zero,one_mul]
  unfold joinedBend innerBend
  rw [he.self_of_nhds,he.fderiv_eq]

theorem inner_ring_eq (j : ℕ) {s b : ℝ} (hs : 0 < s) (hb : 2 * s ≤ b) :
    K.innerRing S k j s = K.joinedRing S k b j s := by
  funext l y
  by_cases hm : K.momentAt l y < 2 * s
  · unfold innerRing joinedRing joinedDensity stripWeight
    by_cases hy : y ∈ K.collar S (i₀ l)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← K.joined_flux S k b hy]
      unfold joinedLevel frozen
      rw [level_flux,K.inner_bend_eq S k (lt_of_lt_of_le (by positivity) hb)
        hy.1 (hm.trans_le hb)]
      rfl
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  simp only [innerRing,joinedRing,rise_last hs (le_of_not_gt hm),zero_mul]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
