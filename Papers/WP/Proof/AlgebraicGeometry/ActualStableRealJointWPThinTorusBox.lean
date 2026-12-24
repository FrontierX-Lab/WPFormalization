import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTorusMass

/-! The sharp angular cuts compute the physical multi-boundary box. -/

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
variable (h : 2 < 2 * g + (n + q.length)) {b : ℕ} (W : (domains h).FiniteCover b)
variable (e : PairList.Pairs (Graft.root hg (n + q.length)) (q.map Prod.snd).length)
local notation "p₀" => fun i : K₀ => ((e (i,false)).val : u₀)
local notation "q₀" => fun i : K₀ => ((e (i,true)).val : u₀)
local notation "a₀" => fun i : K₀ => ((r₀).get i) ^ 2 / 2

include e
theorem separated : (∀ i, (p₀) i ≠ (q₀) i) ∧
    (∀ i j, i ≠ j → (p₀) i ≠ (p₀) j ∧ (p₀) i ≠ (q₀) j) := by
  constructor
  · intro i hi
    have he := e.injective (Subtype.ext hi)
    simp at he
  intro i j hij
  constructor <;> intro h'
  · exact hij (congrArg Prod.fst (e.injective (Subtype.ext h')))
  exact hij (congrArg Prod.fst (e.injective (Subtype.ext h')))

set_option maxHeartbeats 950000 in
-- The root of the FN cuts is exactly the measured all-cusp surface.
theorem physical_box (hn : 0 < n) (hr : rectangle q) (hd : (q.map Prod.fst).Nodup)
    (ha : Tiny (a₀)) (X : Site h W)
    (A : ∀ i, TurnAtlas h ((p₀) i) ((q₀) i)) (hA : ∀ i, (A i).Transverse h) :
    boxIntegral (labelMass g n) q 0 = mass h W X A (a₀) := by
  obtain ⟨hp,hq⟩ := separated hg q e
  rw [← prescribed_mass hg hn q hr hd e]
  exact measured h W X A (by omega) (by omega) hp hq hA ha

theorem physical (hn : 0 < n) (hr : rectangle q) (hd : (q.map Prod.fst).Nodup)
    (ha : Tiny (a₀)) :
    ∃ (X : Site h W) (A : ∀ i, TurnAtlas h ((p₀) i) ((q₀) i)), (∀ i, (A i).Transverse h) ∧
      boxIntegral (labelMass g n) q 0 = mass h W X A (a₀) := by
  obtain ⟨X⟩ := site h W (by unfold WP.dimension; omega)
  choose A hA using fun i => transverse_atlas h (by omega) ((separated hg q e).1 i)
  exact ⟨X,A,hA,physical_box hg q h W e hn hr hd ha X A hA⟩

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
