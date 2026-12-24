import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitIntegral

/-! Labelled pants on the reference surface, including when both ends are cusps. -/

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


variable {i j : Fin S.n}

theorem ends_of_cut (U : NeckCut S 1 w) (hne : j ≠ i)
    (ha : pslConjugateOrInverse (S.P.generator i) U.a)
    (hb : pslConjugateOrInverse (S.P.generator j) U.b) : Ends S i j w := by
  have he := @pslConjugateOrInverse_equivalence Γ
  refine ⟨hne,⟨U⟩,fun T => ?_,fun T => ?_⟩
  · obtain ⟨d,hd,_⟩ := label_eq.mp (U.names.trans T.names.symm)
    exact he.trans ha ⟨d,Or.inl hd⟩
  obtain ⟨d,_,hd⟩ := label_eq.mp (U.names.trans T.names.symm)
  exact he.trans hb ⟨d,Or.inl hd⟩

theorem Ends.face (h : Ends S i j w) (U : NeckCut S 1 w) : Nonempty (Face U) := by
  have hh := h.contacts U
  have ha := h.root U
  have hb := h.other U
  have hv : U.extend.D.cuspVertex j = U.extend.D.cuspVertex i := hh.cusp 1
  obtain ⟨s,hs⟩ := hh.incident 0
  have eq := @pslConjugateOrInverse_equivalence Γ
  have ht : Nonempty (Three U U.extend.D i) := by
    refine ⟨⟨.inl ⟨i,rfl⟩,.inl ⟨j,hv⟩,.inr ⟨(0,s),hs⟩,
      ?_,(by intro hc; cases hc),(by intro hc; cases hc),hh.count.1,hh.count.2,
      eq.symm ha,eq.symm hb,?_⟩⟩
    · intro he
      exact h.ne (Subtype.mk.inj (Sum.inl.inj he)).symm
    change pslConjugateOrInverse _ (U.axis 0).deck
    simpa using U.neck 0
  obtain ⟨T⟩ := ht
  obtain ⟨P⟩ := automatic_basis i (U.star hh) T
    (based_at U ha (Or.inl (cusp _ ⟨j,hb⟩)) (by decide)) ha (Or.inl ⟨j,hb⟩)
    ⟨0,eq.symm (by simpa using U.neck 0)⟩
  exact ⟨P.face hh⟩

theorem Ends.orbit (h : Ends S i j w) (h' : Ends S i j w') (U : NeckCut S 1 w)
    (V : NeckCut S 1 w') (hu : IsConj U.a V.a) : ∃ u : S.G, u • w = w' := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  have hh := h.contacts U
  have hk := h'.contacts V
  have he : SameGraph U V := Star.exterior_iso (U.star hh) (V.star hk)
    (fun t => by rw [hh.old_iff t,hk.old_iff t])
  have hr : RootMatch U V := ⟨cusp _ ⟨i,h'.root V⟩,
    fun f => hu.symm.trans (preserved U.a ⟨i,h.root U⟩ f)⟩
  exact outer_orbit (h.face U).some (h'.face V).some hr j (h.other U) (h'.other V) l he.some

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
