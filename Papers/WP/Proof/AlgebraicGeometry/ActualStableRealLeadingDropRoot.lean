import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingTrivalentChild

/-! Dropping the marked pants factor is an isomorphism on the geometric groups. -/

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


variable {Y : Fin d → Fixed} {m : ℕ}

structure Residual (Y : Fin d → Fixed) (m : ℕ) where
  pick : Fin m ↪ Fin d
  omitted : ∀ c, c ∉ range pick → (Y c).g = 0 ∧ (Y c).n = 3

namespace Residual

variable (R : Residual Y m)

abbrev kids := Y ∘ R.pick

def project : groups Y →* groups R.kids where
  toFun f i := f (R.pick i)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem onto : Surjective R.project := by
  intro y
  have hall (c : Fin d) : ∃ u : (Y c).G, ∀ i (h : R.pick i = c),
      h ▸ (show (Y (R.pick i)).G from y i) = u := by
    by_cases hc : c ∈ range R.pick
    · obtain ⟨i,rfl⟩ := hc
      refine ⟨y i,fun j h => ?_⟩
      obtain rfl := R.pick.injective h
      rfl
    exact ⟨1,fun i h => False.elim (hc ⟨i,h⟩)⟩
  choose u hu using hall
  exact ⟨u,funext fun i => (hu (R.pick i) i rfl).symm⟩

theorem faithful : Injective R.project := by
  intro f g h
  funext c
  by_cases hc : c ∈ range R.pick
  · obtain ⟨i,rfl⟩ := hc
    exact congrFun h i
  obtain ⟨hg,hn⟩ := R.omitted c hc
  exact (trivalent_group (Y c) hg hn).elim _ _

def iso : groups Y ≃* groups R.kids := MulEquiv.ofBijective R.project ⟨R.faithful,R.onto⟩

end Residual

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
