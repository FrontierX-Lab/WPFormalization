import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStraighten

/-! The signed meridians form an actual free basis for every simple neck realization. -/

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

theorem automatic_basis (C : Star S.g i K.extend.D)
    (T : Three K K.extend.D i) (hv : Based K)
    (ha : pslConjugateOrInverse (S.P.generator i) K.a)
    (hb : labelled S.P K.b ∨ ∃ e, pslConjugateOrInverse (K.axis e).deck K.b)
    (hc : ∃ e, pslConjugateOrInverse (K.axis e).deck (K.b * K.a)) :
    Nonempty (Chamber K) := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨P⟩ := anchor_plant l K i T
  obtain ⟨Q,hQ⟩ := P.aligned
  exact Q.label_basis (Q.straighten C hv hQ ha hb hc)

theorem edge_basis (e : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e)) :
    Nonempty (Chamber K) := by
  obtain ⟨T⟩ := edge_three hS hd i σ e K
  have h := edge_root hS hd i σ e K
  have hb : labelled S.P K.b := ⟨_,second_label hS hd i σ e K⟩
  exact automatic_basis i (K.star (edge_contacts hS hd i σ e K)) T
    (based_at K h (Or.inl (cusp _ hb)) (by decide)) h (Or.inl hb)
    ⟨0,(@pslConjugateOrInverse_equivalence Γ).symm (by simpa using K.neck 0)⟩

theorem bend_basis (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)) :
    Nonempty (Chamber K) := by
  obtain ⟨T⟩ := bend_three hS hd i σ e K
  have h := bend_root hS hd i σ e K
  have eq := @pslConjugateOrInverse_equivalence Γ
  exact automatic_basis i (K.star (bend_contacts hS hd i σ e K)) T
    (based_at K h (Or.inr (by decide)) (by decide)) h
    (Or.inr ⟨0,eq.symm (by simpa using K.neck 0)⟩) ⟨1,eq.symm (by simpa using K.neck 1)⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
