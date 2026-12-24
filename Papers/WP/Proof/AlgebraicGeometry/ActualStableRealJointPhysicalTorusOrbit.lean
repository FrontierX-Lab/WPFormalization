import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTorusGraph

/-! The positive one-holed torus census has exactly one return orbit. -/

noncomputable section
set_option autoImplicit false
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

namespace Trinion.Single

open FreeGroup (of)

local notation "Γ" => Subtype.val (Fixed.Source S)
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

variable (hr : pantsDimension S.g S.n = 1) (hn : S.n = 1)

theorem meridian (e : (D).Bend) (K : NeckCut S 1 ((D).bendCode e)) :
    pslConjugateOrInverse (S.P.generator i) K.a := by
  obtain ⟨x,y,h,hx,_⟩ := (D).bend_inner e
  exact first_label i K x y h
    ((root_runs_iff σ _ (D).base (D).interior i (hS i)).mp (negative_runs _ _ _ hx))

theorem match_meridians (e t : (D).Bend) (K : NeckCut S 1 ((D).bendCode e))
    (K' : NeckCut S 1 ((D).bendCode t)) : RootMatch K K' := by
  obtain ⟨x,y,h,hx⟩ := (D).bend_inner e
  obtain ⟨a,b,k,ha⟩ := (D).bend_inner t
  have he : x = a := (D).negative_eq hx.1 ha.1
  subst a
  exact root_match (negative_label σ _ _ _ hx.1) h k

include hr hn in
theorem single : Subsingleton (returnOrbits hS hd i σ) := by
  constructor
  intro u v
  obtain ⟨e,he⟩ := seedWord_mem u
  obtain ⟨t,ht⟩ := seedWord_mem v
  apply Subtype.ext
  rw [← seedWord_orbit u,← seedWord_orbit v,← he,← ht]
  obtain ⟨K,hb,_⟩ := waist hS hd i σ hr e
  obtain ⟨K',hb',_⟩ := waist hS hd i σ hr t
  let l := classicalLift (Deck Γ) (S.Source).val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) S.Source.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) S.Source.val.property.2
  exact (MulAction.orbit_eq_iff.mpr (same_orbit K hr hn l K' i
    (match_meridians hS hd i σ e t K K') (meridian hS hd i σ t K') hb hb')).symm

include hn in
theorem inhabited : Nonempty (returnOrbits hS hd i σ) := by
  obtain ⟨e⟩ := one_boundary_bend hS hd i σ hn
  let w := (D).bendCode e
  exact ⟨⟨MulAction.orbit S.G w,w,⟨e,rfl⟩,rfl⟩⟩


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
