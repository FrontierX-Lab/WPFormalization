import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleSelfRing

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


def selfIntegral (δ : ℝ) (j : ℕ) :=
  a * (∑ l, ∫ y, K.selfRing S k b j δ l y)

theorem self_exact (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    {j : ℕ} (hj : 2 * shieldSize j ≤ shieldSize k) {δ r : ℝ} (hd : 0 < δ)
    (hb : 0 < b) (hb' : 4 * b < r)
    (hr' : r ≤ a / 4)
    (hc : ∀ (i : J₀) (x : V), x ∈ K.strip i → K.moment i x < r → x ∈ K.unitRegion S i)
    (hw : ∀ (i : J₀) (y : V), y ∈ interior hr i →
      r / 2 ≤ K.moment i y → K.radialCut δ i y = 1) :
    (∀ l, Integrable (K.selfRing S k b j δ l)) ∧
      K.selfIntegral S k b δ j = K.commonIntegral S k b δ j := by
  have ht : 0 < 2 * b := by positivity
  have hu : 2 * (2 * b) < r := by linarith
  have hi := (K.common_exact S k b hK hT hj hd hb hb' hr' hc hw).1
  obtain ⟨hf,hz⟩ := K.radial_stokes S k b hK hT j hd ht hu hr' hc hw
  obtain ⟨hg,he⟩ := K.self_stokes S k b hK hT j hd ht hu hr' hc hw
  have hh (l : b₀) : K.selfRing S k b j δ l = fun y =>
      K.selfTestFlux S k b j δ (2 * b) l y - K.testFlux S k b j δ (2 * b) l y +
        K.commonRing S k b j δ l y := by
    funext y
    rw [K.self_ring_sub S k b hK hT hj hd ht hu hr' hc hw hb le_rfl,
      K.common_ring_sub S k b hK hT hj hd ht hu hr' hc hw]
    abel
  refine ⟨fun l => by rw [hh]; exact ((hg l).sub (hf l)).add (hi l),?_⟩
  have ha (l : b₀) : (∫ y, K.selfRing S k b j δ l y) =
      (∫ y, K.selfTestFlux S k b j δ (2 * b) l y) - (∫ y, K.testFlux S k b j δ (2 * b) l y) +
        ∫ y, K.commonRing S k b j δ l y := by
    rw [hh,← integral_sub (hg l) (hf l)]
    exact integral_add ((hg l).sub (hf l)) (hi l)
  simp only [selfIntegral,commonIntegral,ha,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    he,hz,sub_zero,zero_add]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
