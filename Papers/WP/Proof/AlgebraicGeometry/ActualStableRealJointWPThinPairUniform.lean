import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairChoice

/-! Read the joint law on every choice of distinct labels on the same all-cusp space. -/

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
namespace PairList

variable {S : Fixed}
local notation "Γ" => S.Source.val


open Sweep Cutting WP.Analysis.DifferentialPolynomials

variable {g n : ℕ} (hg : 3 ≤ g) (hn : 0 < n) (q : List (Fin n × ℝ))
    (hr : rectangle q) (hd : (q.map Prod.fst).Nodup)
local notation "S₀" => root hg (n + q.length)
local notation "r₀" => q.map Prod.snd

include hn hr hd in
theorem prescribed_mass (A : Pairs (S₀) (r₀).length) :
    ((S₀).ν (raw (S₀) (r₀) A)).toReal = boxIntegral (labelMass g n) q 0 := by
  obtain ⟨B,_,he,hA⟩ := prescribe hg hn q hr hd (S₀) rfl 0 (fun _ _ => rfl)
    (root_perm hg q) A
  rw [← raw_eq hA (small q hr)]
  exact (he (Graft.profile (S₀)) 0 (fun _ _ => rfl) (root_perm hg q)).trans
    (box_actual hg hn q (fun z h => (hr z h).1) 0 (fun _ => le_rfl)).symm

def AllPairTests : Prop :=
  ∀ (g n : ℕ) (hg : 3 ≤ g) (_ : 0 < n) (q : List (Fin n × ℝ)), 0 < q.length →
    2 * n + q.length ≤ 3 * g - 3 → (q.map Prod.fst).Nodup → rectangle q →
    ∀ A : Pairs (root hg (n + q.length)) (q.map Prod.snd).length,
    ((root hg (n + q.length)).ν
      (raw (root hg (n + q.length)) (q.map Prod.snd) A)).toReal =
      boxIntegral (boundaryValue g n) q 0

theorem prescribed_iff : HigherBoundary ↔ AllPairTests := by
  rw [higher_iff]
  constructor
  · intro h g n hg hn q hp hs hd hr A
    rw [prescribed_mass hg hn q hr hd,
      ← raw_joint_mass hg hn q hr hd]
    exact h g n hg hn q hp hs hd hr
  intro h g n hg hn q hp hs hd hr
  exact h g n hg hn q hp hs hd hr _

end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
