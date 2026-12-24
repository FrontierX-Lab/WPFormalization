import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalSingleWaist

/-! All chambers above the unique torus cut form a single orbit of trivalent components. -/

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


include hr in
theorem trivalent (c : Fin (K.data l).components) :
    (K.data l).genus c = 0 ∧ (K.data l).boundaryCount c = 3 := by
  have h := prescribedNativeTuple_simple_disjoint Γ l K.axis K.simple
  let hf := actual_reference_native_finite_area S.Source l
  exact actual_full_rank_native_cut_trivalent l.group (prescribedNativeTuple Γ l K.axis)
    h.1 h.2.1 h.2.2 hf (peripheralCuspClassEquiv Γ l S.P)
    (actual_reference_geometricGenus S.Source l hf S.P (actualWPPants S.g S.n S.hs))
    S.hs hr.symm c

include hr hn l in
theorem unique_component : (K.data l).components = 1 := by
  have h := K.euler l
  have hz := Finset.sum_eq_zero
    (s := (Finset.univ : Finset (Fin (K.data l).components)))
    (f := (K.data l).genus) (fun c _ => (trivalent K hr l c).1)
  rw [hz] at h
  unfold pantsDimension at hr
  omega

include hr hn l in
theorem unique_vertex (v u : Vertex Γ K.axis) : ∃ d : Deck Γ, d • v = u := by
  let J := componentEquiv l.group (prescribedNativeTuple Γ l K.axis)
    (prescribedNativeTuple_simple_disjoint Γ l K.axis K.simple).1
    (prescribedNativeTuple_simple_disjoint Γ l K.axis K.simple).2.1
    (prescribedNativeTuple_simple_disjoint Γ l K.axis K.simple).2.2
    (actual_reference_native_finite_area S.Source l) (peripheralCuspClassEquiv Γ l S.P)
  have he : K.locate l v = K.locate l u := by
    have h := unique_component K hr hn l
    exact Fin.ext (by omega)
  apply (Classical.downstairs_component_orbit Γ K.axis K.simple v u).mp
  exact (originalNativeCutDownstairsVertexEquiv Γ l K.axis).symm.injective (J.injective he)

include hr hn in
theorem three (i : Fin S.n) (ha : pslConjugateOrInverse (S.P.generator i) K.a)
    (hb : pslConjugateOrInverse (K.axis 0).deck K.b) :
    Nonempty (Three K (K.data l) i) := by
  let c := (K.data l).cuspVertex i
  have h := unique_component K hr hn l
  have he (j : Fin 2) : (K.data l).edgeVertex (0,j) = c := Fin.ext (by omega)
  have eq := @pslConjugateOrInverse_equivalence Γ
  refine ⟨⟨.inl ⟨i,rfl⟩,.inr ⟨(0,0),he 0⟩,.inr ⟨(0,1),he 1⟩,
    (by intro hc; cases hc),(by intro hc; cases hc),?_,(trivalent K hr l c).2,
    (trivalent K hr l c).1,eq.symm ha,eq.symm hb,?_⟩⟩
  · intro hx
    exact Fin.zero_ne_one (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj hx))).2
  change pslConjugateOrInverse _ (K.axis 0).deck
  simpa using K.neck 0


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
