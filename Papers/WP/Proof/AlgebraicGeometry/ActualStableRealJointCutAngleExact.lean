import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleOuter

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

theorem joined_test {j : ℕ} {r : ℝ} (hr' : 0 < r)
    (hd : NullDerivative r K.momentAt (K.joinedDensity S k b j))
    {s : ℝ} (hs : 0 < s) (hu : 2 * s < r) :
    (∀ l, Integrable (K.joinedRing S k b j s l)) ∧
      (∑ l, ∫ y, K.joinedRing S k b j s l y) =
        stripMass r K.momentAt (K.joinedDensity S k b j) := by
  have ht : OnStrip r (deriv (rise s)) := by
    refine ⟨s,2 * s,hs,hu,?_⟩
    intro t hn
    rcases le_or_gt t s with h|h
    · exact rise_first hs h
    exact rise_last hs (le_of_not_gt fun ht => hn ⟨h,ht⟩)
  refine hd.strip_test (fun _ => K.moment_measurable _) hr'
    (contDiff_one_iff_deriv.mp (rise_smooth s)).2 ht ?_
  have he : (∫ x in s..(2 * s), deriv (rise s) x) = ∫ x, deriv (rise s) x := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    exact ⟨lt_of_not_ge (fun h => hx (rise_first hs h)),
      le_of_not_gt fun h => hx (rise_last hs h.le)⟩
  rw [← he,rise_mass hs]

theorem joined_ring_exact (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    {j : ℕ} (hj : 2 * shieldSize j ≤ shieldSize k)
    {r : ℝ} (hr' : r ≤ a / 4)
    (hc : ∀ (i : J₀) (x : V), x ∈ K.strip i → K.moment i x < r → x ∈ K.unitRegion S i)
    (hb : 0 < b) (hb' : 4 * b < r) {s : ℝ} (hs : 0 < s) (hu : 2 * s < r) :
    (∀ l, Integrable (K.joinedRing S k b j s l)) ∧
      a * (∑ l, ∫ y, K.joinedRing S k b j s l y) = K.sectionIntegral j := by
  have hd := K.joined_const S k b hK hT hj hr' hc
  have hp : 0 < r := lt_trans (by positivity) hu
  obtain ⟨hi,he⟩ := K.joined_test S k b hp hd hs hu
  have hrb : 2 * (2 * b) < r := by linarith
  have hw := (K.joined_test S k b hp hd (by positivity) hrb).2
  rw [K.joined_outer S k b hb j le_rfl (fun i y hy hm => hc i y hy (hm.trans hrb))] at hw
  refine ⟨hi,?_⟩
  rw [he,← hw]
  exact (K.test_ring hK hT j (by positivity) (hrb.trans_le hr')).2

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
