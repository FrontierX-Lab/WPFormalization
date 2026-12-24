import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMatched

/-! The physical comparison now concerns just the child readouts on a fixed ordered cut. -/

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

variable {L : List ℝ} (B : BoundaryList S i L)

def ExitMatch (e : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e))
    (j : Other L) (h : (D).destination e = (B.get j).val) : Prop :=
  ∃ (P : K.Completion) (u : (K.selected P).Supported),
    Matched K ((K.selected P).outer (exists_chart P.val).some) rfl
      (fun G => (K.selected P).outerRim G u) (fun _ => funext (K.selected_axis P))
      (exit_labels hS hd i σ B e K j h).choose

def ReturnMatch (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)) : Prop :=
  ∃ (P : K.Completion) (u : (K.selected P).Supported),
    Matched K ((K.selected P).inner (exists_chart P.val).some) rfl
      (fun G => (K.selected P).innerRim G u) (fun _ => funext (K.selected_axis P))
      (return_labels hS hd i σ B e K).choose_spec.choose

theorem exit_compare (e : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e))
    (j : Other L) (h : (D).destination e = (B.get j).val) (hu : ExitMatch hS hd i σ B e K j h) :
    ExitOrderedSlices S i (exterior S.g j.val L) ((D).edgeCode e) := by
  obtain ⟨P,u,hh⟩ := hu
  exact ⟨K,P,u,hh.ordered (exit_labels hS hd i σ B e K j h).choose_spec⟩

theorem return_compare (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e))
    (hu : ReturnMatch hS hd i σ B e K) :
    ReturnOrderedSlices S i (kindData S.g L (cutKind hS hd i σ B e K)) ((D).bendCode e) := by
  obtain ⟨P,u,hh⟩ := hu
  exact ⟨K,P,u,hh.ordered (return_labels hS hd i σ B e K).choose_spec.choose_spec⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
