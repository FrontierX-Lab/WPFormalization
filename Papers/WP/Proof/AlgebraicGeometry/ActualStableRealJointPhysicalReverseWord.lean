import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalReverseMark

/-! Reversing the cuff sends a directed return to its reversed word. -/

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


include hr hn l in
theorem classify_move (K' : NeckCut S 1 w') (i : Fin S.n) (hA : RootMatch K K')
    (ha' : pslConjugateOrInverse (S.P.generator i) K'.a)
    (hb : pslConjugateOrInverse (K.axis 0).deck K.b)
    (hb' : pslConjugateOrInverse (K'.axis 0).deck K'.b)
    (f : S.M.geometricAut)
    (hm : pslConjugateOrInverse (K'.axis 0).deck (f.val (K.axis 0).deck)) :
    mappingClassOf S.P S.M f • w = w' ∨ mappingClassOf S.P S.M f • w = flipPair w' := by
  have E := @pslConjugateOrInverse_equivalence Γ
  have hc : pslConjugateOrInverse (K.b * K.a) (K.axis 0).deck := by simpa using K.neck 0
  have hd := classify K' hr hn l i ha' hb' (hA.2 f)
    (E.trans hm (signed_move (S := S) f.val hb))
    (by rw [← map_mul]; exact E.trans hm (signed_move (S := S) f.val (E.symm hc)))
  rw [← smul_label,K.names] at hd
  exact hd

include hr hn l in
theorem reverse_word (i : Fin S.n) (ha : pslConjugateOrInverse (S.P.generator i) K.a)
    (hb : pslConjugateOrInverse (K.axis 0).deck K.b) :
    ∃ u : S.G, u • w = flipPair w := by
  obtain ⟨f,d,hf⟩ := reverse_map K hr hn l
  refine ⟨mappingClassOf S.P S.M f,?_⟩
  have hA : RootMatch K K := ⟨cusp _ ⟨i,ha⟩,preserved _ ⟨i,ha⟩⟩
  refine (classify_move K hr hn l K i hA ha hb hb f ⟨d,Or.inr hf⟩).resolve_left fun he => ?_
  let u : MulAction.stabilizer S.G w :=
    ⟨mappingClassOf S.P S.M f,MulAction.mem_stabilizer_iff.mpr he⟩
  obtain ⟨k,hk⟩ := K.oriented u
  have h := congrFun (MulAction.mem_stabilizer_iff.mp k.property) 0
  change k.val.val • ConjClasses.mk (K.axis 0).deck = ConjClasses.mk (K.axis 0).deck at h
  rw [hk,show u.val = mappingClassOf S.P S.M f from rfl,markingClassOf_conjClass,
    ConjClasses.mk_eq_mk_iff_isConj] at h
  have ht : IsConj (K.axis 0).deck⁻¹ (f.val (K.axis 0).deck) := isConj_iff.mpr ⟨d,hf.symm⟩
  exact referenceAxis_not_isConj_inv l (K.axis 0) (ht.trans h).symm


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
