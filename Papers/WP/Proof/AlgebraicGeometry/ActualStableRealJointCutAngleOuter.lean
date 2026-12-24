import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleConstant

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

local notation "W₁" => FiniteCover.tracePartition S₀ V₀

def joinedRing (j : ℕ) (s : ℝ) (l : b₀) (y : V) :=
  deriv (rise s) (K.momentAt l y) * K.joinedDensity S k b j l y

theorem joined_outer (hb : 0 < b) (j : ℕ) {s : ℝ} (hs : 2 * b ≤ s)
    (hc : ∀ (i : J₀) (y : V), y ∈ K.strip i → K.moment i y < 2 * s →
      y ∈ K.unitRegion S i) :
    K.joinedRing S k b j s = K.ringDensity j s := by
  have hp : 0 < s := lt_of_lt_of_le (by positivity) hs
  funext l y
  by_cases h₁ : s < K.momentAt l y
  · by_cases h₂ : K.momentAt l y < 2 * s
    · unfold joinedRing ringDensity joinedDensity densityAt sectionMass stripWeight
      have hi : (W₁).chart l = i₀ l := rfl
      rw [hi]
      by_cases hy : y ∈ K.strip (i₀ l)
      · have hd : y ∈ K.collar S (i₀ l) := ⟨hy,hc _ _ hy h₂⟩
        have ht : 2 * b < K.moment (i₀ l) y := hs.trans_lt h₁
        have hu : K.blendWeight k b (i₀ l) =ᶠ[𝓝 y] 0 := by
          filter_upwards [(K.strip_smooth _ hy).continuousAt.eventually (lt_mem_nhds ht)]
            with z hz
          unfold blendWeight
          rw [rise_right hb (le_of_lt hz),sub_self,zero_mul]
          rfl
        rw [Set.indicator_of_mem hd,Set.indicator_of_mem hy,
          K.joined_off S k b hu,K.joined_off S k b hu]
        rfl
      have hd : y ∉ K.collar S (i₀ l) := fun h => hy h.1
      rw [Set.indicator_of_notMem hd,Set.indicator_of_notMem hy]
    simp only [joinedRing,ringDensity,rise_last hp (le_of_not_gt h₂),zero_mul]
  simp only [joinedRing,ringDensity,rise_first hp (le_of_not_gt h₁),zero_mul]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
