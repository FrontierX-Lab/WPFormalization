import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCutTraceCongruence
import Papers.WP.Proof.Local.BorderedSource.SingletonCutShoreTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingReadChild

/-! Changing based lifts and reversing individual axes preserves the kernel computation. -/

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

open MeasureTheory
variable {E : Type} [MeasurableSpace E] {μ : Measure E}
variable {V : LengthView μ r} {pr : ℝ × ℝ → E} {A : Adapted S V w pr}

local notation "H" => MulAction.stabilizer S.G w
local notation "T" => referenceOrderedOrientedStabilizer S.M a

def NeckCut.rebase (K : NeckCut S r w) (ha : IsSimpleCut S.Source.val a)
    (h : ∀ i, pslConjugateOrInverse (K.axis i).deck (a i).deck) : NeckCut S r w where
  a := K.a
  b := K.b
  names := K.names
  axis := a
  simple := ha
  neck i := (pslConjugateOrInverse_equivalence (Γ := S.Source.val)).trans (K.neck i) (h i)

namespace Restricted

variable (F : Restricted S w a Y) (K : NeckCut S r w) (ha : K.axis = a)
    (R : Residual Y m) (x : PositiveLengths r) (B : Parts A.D R.kids)

theorem signed_kernel (C : A.Rim)
    (hC : ∀ i, pslConjugateOrInverse (C.axis i).deck (a i).deck) :
    (F.project K ha R).ker = Subgroup.closure C.generators := by
  obtain ⟨E,_,he,_⟩ := original_cut_chambers_of_equal_traces S.Source.val C.axis a
    (fun i => (pslAxisTrace_eq_of_conjugateOrInverse _ _ (hC i)).symm)
  have hh (v : C.Chamber) (g : Deck S.Source.val) : g • E v = E v ↔ g • v = v := by
    have h : E (g • v) = g • E v := he g v
    rw [← h,E.injective.eq_iff]
  have hn : C.Noncyclic := by
    intro v
    have h : CutTree.componentStabilizer S.Source.val C.axis v =
        CutTree.componentStabilizer S.Source.val a (E v) := by
      ext g
      rw [mem_componentStabilizer_iff,mem_componentStabilizer_iff]
      exact (hh v g).symm
    rw [h]
    exact F.noncyclic (E v)
  apply C.exactness _ _ F.chamber.first hn
  intro u f hf
  change R.project (F.action (K.carrier _ F.chamber u)) = 1 ↔ _
  rw [← R.project.map_one,R.faithful.eq_iff,F.kernel _ f
    (hf.trans (K.carrier_val _ F.chamber u).symm)]
  constructor
  · intro h v
    obtain ⟨b,hb⟩ := h (E v)
    exact ⟨b,fun z hz => hb _ ((hh v z).mpr hz)⟩
  intro h t
  obtain ⟨v,rfl⟩ := E.surjective t
  obtain ⟨b,hb⟩ := h v
  exact ⟨b,fun z hz => hb _ ((hh v z).mp hz)⟩

def signed_restriction (h : F.Compatible R A x B) (C : A.Rim)
    (hC : ∀ i, pslConjugateOrInverse (C.axis i).deck (a i).deck)
    (K : NeckCut S r w) (ha : K.axis = a) : C.Restriction x B where
  restrict := F.project K ha R
  onto := F.surjective K ha R
  exactness := F.signed_kernel K ha R C hC
  child := F.read_child K ha R x B h

end Restricted

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
