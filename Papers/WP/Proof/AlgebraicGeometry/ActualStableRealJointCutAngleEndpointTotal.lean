import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleEndpointAE
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentTransfer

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



open Physical.Weak.RingFlux
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
variable (S : K.PatchList)
local notation "PF" => AngleField (Y₀) (K.collar S)
variable (p q : AngleField (realDiagram (arrows hr)) (K.collar S))

def endpointTotal (k j : ℕ) (δ : ℝ) :=
  ∑ l, ∫ y, K.barrier j (i₀ l) y * K.endpointFlux S q k δ l y

def comparisonTotal (δ : ℝ) :=
  ∑ l, ∫ y, K.comparisonFlux S q δ l y

def Unmasked (j : ℕ) (δ : ℝ) :=
  ∀ l, Integrable (K.comparisonFlux S q δ l) ∧
    (fun y => K.barrier j (i₀ l) y * K.comparisonFlux S q δ l y) =ᵐ[volume]
      K.comparisonFlux S q δ l

theorem endpoint_mass (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ (q : AngleField (Y₀) (K.collar S)) (k j : ℕ), 2 * shieldSize j ≤ shieldSize k →
      K.clearSide S q j s → K.Unmasked S q j δ →
      (∀ l, Integrable fun y => K.barrier j (i₀ l) y * K.endpointFlux S q k δ l y) ∧
        K.endpointTotal S q k j δ = K.sectionIntegral j - K.comparisonTotal S q δ := by
  obtain ⟨d,hd,hw⟩ := hS.2
  let b := min d (a / 4)
  have hb : 0 < b := lt_min hd (div_pos K.positive (by norm_num))
  have hu : b ≤ a / 4 := min_le_right _ _
  have hc (i : J₀) (y : V) (hy : y ∈ K.strip i) (hm : K.moment i y < b) :
      y ∈ K.unitRegion S i := (hw i y hy.1 (hm.trans_le (min_le_left _ _))).1
  refine ⟨b / 4,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,K.radial_active hb hu,K.radial_band (half_pos hb),
    K.physical_exact S hK hT hS] with δ hδ ha hr' hp q k j hj hq hs
  obtain ⟨hi,he⟩ := hp k j hj
  have hv := K.corner_ring_zero S (K.collarTurn S k b) q hK hT j hδ
    (show 0 < b / 4 by positivity) (show 2 * (b / 4) < b by linarith) hu hc hr' hq
  rw [← he]
  refine endpoint_transfer (P := fun l y => K.barrier j (i₀ l) y * K.physicalFlux S k δ l y)
    (C := K.comparisonFlux S q δ)
    (F := fun l y => K.barrier j (i₀ l) y * K.endpointFlux S q k δ l y)
    hi (fun l => (hs l).1) hv (fun l => ?_)
  filter_upwards [K.endpoint_ae S q k hb hu hc ha j l,(hs l).2] with y hy hy'
  rw [mul_sub,hy'] at hy
  exact hy

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
