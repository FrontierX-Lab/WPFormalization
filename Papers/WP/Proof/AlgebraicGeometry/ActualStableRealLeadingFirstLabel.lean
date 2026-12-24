import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingTouchVertex

/-! Read the root cusp on each signed code. -/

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

theorem first_label (K : NeckCut S r w) (x y : Deck Γ)
    (h : label x y = w) (hx : x = S.P.generator i ∨ x = (S.P.generator i)⁻¹) :
    pslConjugateOrInverse (S.P.generator i) K.a := by
  obtain ⟨d,hd,_⟩ := label_eq.mp (h.trans K.names.symm)
  rw [hd]
  rcases hx with rfl|rfl
  · exact ⟨d,Or.inl rfl⟩
  exact ⟨d,Or.inr rfl⟩

theorem edge_root (e : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e)) :
    pslConjugateOrInverse (S.P.generator i) K.a := by
  obtain ⟨x,y,h,hx,_⟩ := ((D).signed_edge e).choose_spec.1
  exact first_label i K x y h
    ((root_runs_iff σ _ (D).base (D).interior i (hS i)).mp (negative_runs _ _ _ hx))

theorem bend_root (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)) :
    pslConjugateOrInverse (S.P.generator i) K.a := by
  obtain ⟨x,y,h,hx,_⟩ := (D).bend_inner e
  exact first_label i K x y h
    ((root_runs_iff σ _ (D).base (D).interior i (hS i)).mp (negative_runs _ _ _ hx))

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
