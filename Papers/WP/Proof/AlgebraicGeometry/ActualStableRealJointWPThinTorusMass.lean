import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTorusCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutActiveBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetTransverse

/-! Joint pair laws as integrals of the sharp angular corrections. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


open Physical Physical.Surgery
namespace Torus
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)


open Holonomy

local notation "L₀" => I₀ → ℝ

local notation "d₀" => WP.dimension g n
open Boundary


open Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
local notation "D₀" => actualWPPants g n h
local notation "F₀" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "ν₀" => actualWPStableMeasure g n h 0 (fun _ => le_rfl)
local notation "J₀" => Index (families h)
variable {b : ℕ} (W : (domains h).FiniteCover b)

variable (X : Site h W) {κ : Type} [Fintype κ] {p q : κ → Fin n}
    (A : ∀ i, TurnAtlas h (p i) (q i))

def mass (a : κ → ℝ) :=
  ∑ k, ∫ x, (W.normalized (comparisons h) k).realWeight x *
    pieces h A a (X.view h W (W.piece k).target) (X.N.metrics.curvature 0 (W.piece k).target) x

set_option maxHeartbeats 950000 in
-- Apply the joint identity on the full-measure smooth part of every cover piece.
theorem measured (hn : 0 < n) (hs : 2 < 2 * g + (n - 2))
    (hp : ∀ i, p i ≠ q i) (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    (hA : ∀ i, (A i).Transverse h) {a : κ → ℝ} (ha : Tiny a) :
    ((ν₀) {z | ∀ i, pairMoment (p i) (q i) z < a i}).toReal = mass h W X A a := by
  have hu : MeasurableSet {z : U₀ | ∀ i, pairMoment (p i) (q i) z < a i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pairMoment _ _) measurable_const
  rw [X.mass _ hu,mass]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply integral_congr_ae
  let w := W.normalized (comparisons h) k
  filter_upwards [smooth_full h w] with x hx
  by_cases hw : w.realWeight x = 0
  · unfold w at hw
    simp only [hw,Set.indicator,zero_mul,ite_self]
  have hz : x ∈ smoothOpen h (W.piece k).target := (hx (w.supportReal hw)).2
  have ht := interior h A hs hp hd hA ha (curvature_continuous X.N X.H _ x hz)
    (bands h W X A hn hs hp ha _ hz) (listens h W X hn _ hz)
  rw [ht]
  let E := {z : V | ∀ i, pairMoment (p i) (q i) (X.view h W (W.piece k).target z) < a i}
  let Q := X.N.metrics.curvature 0 (W.piece k).target
  change E.indicator (fun y => w.realWeight y * liouville (Q y)) x =
    w.realWeight x * E.indicator (fun y => liouville (Q y)) x
  by_cases hm : x ∈ E
  · rw [indicator_of_mem hm,indicator_of_mem hm]
  rw [indicator_of_notMem hm,indicator_of_notMem hm,mul_zero]

theorem exists_measured (hdim : 0 < d₀) (hn : 0 < n) (hs : 2 < 2 * g + (n - 2))
    (hp : ∀ i, p i ≠ q i) (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j) :
    ∃ (X : Site h W) (B : ∀ i, TurnAtlas h (p i) (q i)), (∀ i, (B i).Transverse h) ∧
      ∀ a : κ → ℝ, Tiny a →
        ((ν₀) {z | ∀ i, pairMoment (p i) (q i) z < a i}).toReal = mass h W X B a := by
  obtain ⟨X⟩ := site h W hdim
  choose B hB using fun i => transverse_atlas h hs (hp i)
  exact ⟨X,B,hB,fun _ ha => measured h W X B hn hs hp hd hB ha⟩

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
