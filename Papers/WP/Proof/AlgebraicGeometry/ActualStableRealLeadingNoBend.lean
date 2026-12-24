import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedBendCut

/-! A return would give two distinct cuffs on a surface of cuff rank one. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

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
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}

namespace Trinion

open FreeGroup (of)

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements

variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ


open WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.WeilPetersson WP.V5.Local.CoreEndsDictionary
open WP.V5.Stage1.FermiCollar

local notation "Δ" => Fixed.lift σ
local notation "δ" => mixedFrickeNativeDeckEquiv σ Δ

theorem no_bend_rank_one (hr : pantsDimension S.g S.n = 1) (hn : 1 < S.n) :
    IsEmpty (D).Bend := by
  constructor
  intro e
  obtain ⟨K⟩ := bend_cut_marked hS hd i σ (Or.inr hn) e
  let l := classicalLift (Deck Γ) (S.Source).val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) S.Source.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) S.Source.val.property.2
  have H := actual_original_simple_cut_rank_le_pants_dimension l
    (actualWPPants S.g S.n S.hs) K.axis K.simple
  omega

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
