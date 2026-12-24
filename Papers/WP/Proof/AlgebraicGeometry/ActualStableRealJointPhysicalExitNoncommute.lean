import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitCenter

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


open WP.V5.Local.RootClosed WP.Geometry.HyperbolicModel.FreeLoops WP.V5.Stage1.CyclicUnfold

theorem Ends.noncommuting {i j : Fin S.n} (h : Ends S i j w) (U : NeckCut S 1 w) :
    ¬Commute U.a U.b := by
  intro hc
  obtain ⟨x,hx⟩ := h.root U
  obtain ⟨y,hy⟩ := h.other U
  let p := MulAut.conj x (S.P.generator i)
  let q := MulAut.conj y (S.P.generator j)
  have hp : U.a = p ∨ U.a = p⁻¹ := by
    unfold p
    rw [← map_inv]
    exact hx
  have hq : U.b = q ∨ U.b = q⁻¹ := by
    unfold q
    rw [← map_inv]
    exact hy
  have h₁ := primitive_map (MulAut.conj x) _ (show Primitive _ from S.P.primitive i)
  have h₂ := primitive_map (MulAut.conj y) _ (show Primitive _ from S.P.primitive j)
  have hh : Commute p q := by
    rcases hp with hp|hp <;> rcases hq with hq|hq <;> rw [hp,hq] at hc
    · exact hc
    · simpa using hc.inv_right
    · simpa using hc.inv_left
    simpa using hc.inv_left.inv_right
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (primitive_centralizer_mem Γ p h₁ q hh)
  have he := eq_or_inv_of_primitive_zpow p q h₂.2 k hk.symm
  have ha : pslConjugateOrInverse (S.P.generator i) p := ⟨x,Or.inl rfl⟩
  have hb : pslConjugateOrInverse (S.P.generator j) q := ⟨y,Or.inl rfl⟩
  have he' : pslConjugateOrInverse p q := ⟨1,by simpa using he⟩
  have eq := @pslConjugateOrInverse_equivalence Γ
  exact S.P.distinct i j h.ne.symm (eq.trans (eq.trans ha he') (eq.symm hb))

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
