import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTorusStabilizer

/-! The same physical period controls the stabilizer and both lengths. -/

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


open WP.V5.Local.BorderedWP

theorem diagonal (N : NeckWords S 1 w) (F : ClassicalFNCoordinates N.pants S.L)
    (hb : pslConjugateOrInverse (cutAxis N.pants N.D N.slot 0) N.b)
    (x : S.X) :
    let z := (seamCoordinates F (N.slot.symm (.inl 0)) x).1
    readWords (S := S) x w = (z,z) := by
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  have hc : pslConjugateOrInverse (N.b * N.a) (cutAxis N.pants N.D N.slot 0) := by
    simpa using N.neck 0
  have h := read_axis F N.slot ρ 0 ((@pslConjugateOrInverse_equivalence Γ).symm hb)
  have h' := read_axis F N.slot ρ 0 hc
  exact (congrArg (BasedPair.lengths ρ) N.names).symm.trans (Prod.ext h.symm h'.symm)

include hr hn in
theorem chart (i : Fin S.n) (ha : pslConjugateOrInverse (S.P.generator i) K.a)
    (hb : pslConjugateOrInverse (K.axis 0).deck K.b) (hv : Based K)
    (h : Actual (S := S) (MulAction.stabilizer S.G w)) :
    ∃ (B : S.Decomposition) (F : ClassicalFNCoordinates B S.L)
      (k : Fin (pantsDimension S.g S.n)) (u : S.G),
      NativePeriod B k 1 u ∧ MulAction.stabilizer S.G w = Subgroup.zpowers u ∧
      ∀ x : S.X, let z := (seamCoordinates F k x).1
                 readWords (S := S) x w = (z,z) := by
  obtain ⟨T⟩ := hv.polar
  let P := T.cut.defaultCompletion
  let N := T.cut.selected P
  let F := (exists_chart (S := S) N.pants).some
  let C : (N.outer F).Rim := ⟨N.pants,F,rfl,N.covariant F,T.supported P⟩
  have hC : C.axis = T.cut.axis := funext (T.cut.selected_axis P)
  have E := @pslConjugateOrInverse_equivalence Γ
  have hh : pslConjugateOrInverse (T.cut.axis 0).deck T.cut.b := E.trans (E.symm (T.signed 0)) hb
  let l := classicalLift (Deck Γ) (S.Source).val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) S.Source.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) S.Source.val.property.2
  obtain ⟨u,hu,he⟩ := stabilizer C h (generated T.cut hr hn l C i ha hh hC)
  refine ⟨N.pants,F,N.slot.symm (.inl 0),u,hu,he,diagonal N F ?_⟩
  change pslConjugateOrInverse (C.axis 0).deck T.cut.b
  rw [hC]
  exact hh


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
