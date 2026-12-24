import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinOrderedPairs
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTinyBoxes

/-! On arbitrarily short boxes, use one ordered family and a bounded common site. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open Graft Physical.Surgery WP.V5.Local.BasedCarrier
open scoped ENNReal
namespace Torus

open PairList Sweep Cutting WP.Analysis.DifferentialPolynomials
open ComplexEtale ComplexEtale.Forget
variable {g n : ℕ} (hg : 3 ≤ g) (q : List (Fin n × ℝ))
local notation "r₀" => q.map Prod.snd
local notation "K₀" => Fin (r₀).length
local notation "u₀" => Fin (n + q.length)
open Filter
open scoped _root_.Topology

def width : ℝ := min (turnRadius / 2) (1 / 8)

theorem width_pos : 0 < width := lt_min (half_pos turnRadius_pos) (by norm_num)

theorem tiny_bounds (hr : radii q) (hl : ∀ z ∈ q, z.2 < width) :
    rectangle q ∧ Tiny (fun i : K₀ => ((r₀).get i) ^ 2 / 2) := by
  constructor
  · intro z hz
    obtain ⟨hb,hc⟩ := lt_min_iff.mp (hl z hz)
    have hu : turnRadius ≤ ShortExit.bound := min_le_right _ _
    exact ⟨hr z hz,by linarith,by linarith [turnRadius_pos]⟩
  intro i
  obtain ⟨z,hz,he⟩ := List.mem_map.mp ((r₀).get_mem i)
  dsimp only
  rw [← he]
  obtain ⟨hb,hc⟩ := lt_min_iff.mp (hl z hz)
  have hp := hr z hz
  exact ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hb.le 2) (by norm_num),
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hc.le 2) (by norm_num)⟩

variable (hd : (q.map Prod.fst).Nodup)
local notation "E₀" => orderedPairs hg q hd
local notation "p₀" => fun i : K₀ => (((E₀) (i,false)).val : u₀)
local notation "q₀" => fun i : K₀ => (((E₀) (i,true)).val : u₀)
local notation "a₀" => fun i : K₀ => ((r₀).get i) ^ 2 / 2
local notation "h₀" => (show 2 < 2 * g + (n + q.length) by omega)
local notation "h₁" => (show 2 < 2 * g + n by omega)

def Comparison : Prop :=
  ∃ (b : ℕ) (W : (domains h₀).FiniteCover b) (X : Site h₀ W)
      (A : ∀ i, TurnAtlas h₀ ((p₀) i) ((q₀) i)),
    Bounded h₀ W X ∧ (∀ i, (A i).Transverse h₀) ∧
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      |mass h₀ W X A (a₀) - Transfer.iterate h₁ ε q (fun B => B.mass 0)| ≤ δ

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
