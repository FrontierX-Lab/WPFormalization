import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedWaistDistinct

/-! Each genuine residual gap supplies a simple two-axis cut. -/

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
open WP.V5.Stage1.FermiCollar WP.V5.Local.CoreSL WP.V5.Stage1.FGCore
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial

local notation "Δ" => Fixed.lift σ
local notation "Y" => markedImage σ
local notation "δ" => mixedFrickeNativeDeckEquiv σ Δ
local notation "H" => core_invariant (Deck (Y)) Δ
local notation "W" => cuffWall σ i (hS i)

set_option maxHeartbeats 920000 in
-- Use the actual signed deck representatives of the chosen marked gap.
theorem bend_cut_marked (hr : 1 < pantsDimension S.g S.n ∨ 1 < S.n) (e : (D).Bend) :
    Nonempty (NeckCut S 2 ((D).bendCode e)) := by
  let _ : DiscreteTopology (Deck Y) := (Y).property.1
  let _ : IsCancelSMul (Deck Y) ℍ := native_free_of_torsionFree (Deck Y) (Y).property.2
  let _ : DiscreteTopology (Δ).group := lift_discrete (Deck Y) Δ
  let _ : IsCancelSMul (Δ).group ℍ := lift_free (Deck Y) Δ
  obtain ⟨a,b,he,ha,hv,hb⟩ := ((D).signed_bend e).choose_spec.1
  have hx := actual_period σ Δ (D).base (D).interior i (hS i)
  have h : active (event H (D).base (D).interior W)
      (WP.Geometry.HyperbolicGaps.Normal.move H (δ b) W) := by
    rw [hv]
    exact e.val.val.property
  have hz := balanced_return H (D).base (D).interior W (coreDomain_closed _)
    (coreDomain_convex _) (actual_boundary σ) hx ha hb ((D).scheme.internal e).1 h
  rw [← map_mul] at hz
  obtain ⟨u,v,hdis⟩ := hz
  have hy := interior_word (S := S) ((D).unlabelled_first e he)
  have ht := interior_word (S := S) ((D).unlabelled_second e he)
  refine Walk.two σ Δ hS he u v hy ht hdis (different_ends hS hd i σ hr ?_ u hy)
  have hm := (root_runs_iff σ Δ (D).base (D).interior i (hS i)).mp ⟨_,hx,Or.inr ha⟩
  refine ⟨1,?_⟩
  simpa using hm

theorem bend_cut (hr : 1 < pantsDimension S.g S.n) (e : (D).Bend) :
    Nonempty (NeckCut S 2 ((D).bendCode e)) :=
  bend_cut_marked hS hd i σ (Or.inl hr) e

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
