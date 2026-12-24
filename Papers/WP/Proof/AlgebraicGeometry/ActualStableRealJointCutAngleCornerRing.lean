import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCornerReduce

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
def cornerRing (j : ℕ) (δ : ℝ) (l : b₀) :=
  (K.collar S (i₀ l)).indicator fun y =>
    (W₁).weight l y * K.barrier j (i₀ l) y *
      K.cornerValue S p q (i₀ l) y (fderiv ℝ (K.radialCut δ (i₀ l)) y)

theorem corner_ring_zero (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (j : ℕ) {δ s r : ℝ} (hd : 0 < δ) (hs : 0 < s) (hu : 2 * s < r)
    (hr' : r ≤ a / 4)
    (hc : ∀ (i : J₀) (x : V), x ∈ K.strip i → K.moment i x < r → x ∈ K.unitRegion S i)
    (hw : ∀ (i : J₀) (y : V), y ∈ interior hr i →
      r / 2 ≤ K.moment i y → K.radialCut δ i y = 1)
    (hq : K.clearSide S q j s) :
    Vanishing (K.cornerRing S p q j δ) := by
  let D := K.collarTest S hK hT j hd hs hu hr' hc hw
  have he : K.cornerRing S p q j δ =
      cornerField D (K.collarClosed S) p q (K.collarMoment S) a := by
    funext l y
    let i := (i₀ l)
    change (K.collar S i).indicator _ y =
      (W₁).weight l y * K.cornerValue S p q i y (fderiv ℝ (K.radialTest S j δ s i) y)
    by_cases hm : y ∈ K.collar S i
    · rw [Set.indicator_of_mem hm,K.corner_reduce S p q j δ hs hq hm,mul_assoc]
    rw [Set.indicator_of_notMem hm]
    by_cases hz : (W₁).weight l y = 0
    · rw [hz,zero_mul]
    have hx := (W₁).inside l (subset_tsupport _ hz)
    have hf := K.radial_off (i := i) S hK j hd hs hr' hc hw hx hm hu
    rw [hf.fderiv_eq,fderiv_zero,Pi.zero_apply,cornerValue,corner_zero,mul_zero]
  rw [he]
  exact corner_vanish D (K.collarClosed S) p q (K.collarMoment S) a

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
