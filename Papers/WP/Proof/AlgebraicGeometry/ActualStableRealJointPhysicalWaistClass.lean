import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalWaistBased

/-! The ordered word over a simple torus cuff is unique up to the two directions. -/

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
variable (K : NeckCut S 1 w)

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements


variable (hr : pantsDimension S.g S.n = 1) (hn : S.n = 1)
variable (l : SL2Lift (Deck S.Source.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]


theorem reverse_choice {u v t : S.Words}
    (h : u = t ∨ flipPair u = t) (k : v = t ∨ flipPair v = t) :
    u = v ∨ u = flipPair v := by
  rcases h with rfl|rfl
  · exact k.imp Eq.symm Eq.symm
  rcases k with rfl|he
  · exact Or.inr (flip_twice _).symm
  exact Or.inl (flip_twice.injective he.symm)

include hr hn l in
theorem classify (i : Fin S.n)
    (ha : pslConjugateOrInverse (S.P.generator i) K.a)
    (hb : pslConjugateOrInverse (K.axis 0).deck K.b)
    {x y : Deck Γ} (hx : IsConj K.a x)
    (hy : pslConjugateOrInverse (K.axis 0).deck y)
    (hz : pslConjugateOrInverse (K.axis 0).deck (y * x)) :
    label x y = w ∨ label x y = flipPair w := by
  obtain ⟨T⟩ := three K hr hn l i ha hb
  obtain ⟨P⟩ := anchor_plant l K i T
  obtain ⟨Q,hQ⟩ := P.aligned
  have E := @pslConjugateOrInverse_equivalence Γ
  have hu := cusp (S := S) Q.root ⟨i,E.trans ha Q.first⟩
  have hxy : labelled S.P x := by
    obtain ⟨d,hd⟩ := isConj_iff.mp hx
    exact hd ▸ labelled_conj (show labelled S.P K.a from ⟨i,ha⟩) d
  have hc : pslConjugateOrInverse (K.b * K.a) (K.axis 0).deck := by simpa using K.neck 0
  have hv : Based K := common K.simple (Or.inl (cusp _ ⟨i,ha⟩))
    (Or.inr ⟨0,E.symm hb⟩) (Or.inr ⟨0,hc⟩)
  have hV := common (S := S) K.simple (Or.inl (cusp _ hxy))
    (Or.inr ⟨0,E.symm hy⟩) (Or.inr ⟨0,E.symm hz⟩)
  have h₁ := basedLabels Q hb hu (hQ.trans hx) hy hz hV
  have h₂ := basedLabels Q hb hu hQ hb (E.symm hc) hv
  rw [K.names] at h₂
  exact reverse_choice (S := S) h₁ h₂


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
