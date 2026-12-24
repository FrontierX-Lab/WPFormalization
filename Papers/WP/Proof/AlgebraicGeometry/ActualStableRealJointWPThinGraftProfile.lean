import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftShape

/-! Move the other boundary lengths while retaining exactly the same cut and words. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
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
namespace Graft

open scoped ENNReal

variable {S : Fixed} {w : S.Words} (K : NeckCut S 1 w)
open MeasureTheory Filter
local notation "ℓ" => classicalLift (Deck S.Source.val) S.Source.val.property.2
attribute [local instance] disc free


structure Profile (S : Fixed) where
  L : Fin S.n → ℝ
  nonneg : ∀ i, 0 ≤ L i
  mask : ∀ i, S.L i = 0 ↔ L i = 0

def profile (S : Fixed) : Profile S := ⟨S.L,S.hp,fun _ => Iff.rfl⟩

variable (U : Profile S)

abbrev Profile.surface := { S with L := U.L, hp := U.nonneg }

def changeCut : NeckCut U.surface 1 w :=
  ⟨K.a,K.b,K.names,K.axis,K.simple,K.neck⟩

theorem change_support (u : ∀ D : K.Completion, (K.selected D).Supported)
    (D : (changeCut K U).Completion) : ((changeCut K U).selected D).Supported :=
  u ⟨D.val,fun d => ((changeCut K U).selected_axis D d).trans
    ((K.extends_axes ℓ).choose_spec d).symm⟩

theorem change_ends {i j : Fin S.n} (h : Ends S i j w) : Ends U.surface i j w := by
  refine ⟨h.ne,⟨changeCut h.realized.some U⟩,?_,?_⟩
  · intro V
    exact h.root ⟨V.a,V.b,V.names,V.axis,V.simple,V.neck⟩
  intro V
  exact h.other ⟨V.a,V.b,V.names,V.axis,V.simple,V.neck⟩

variable (P : Enumeration K.extend.D 1)

abbrev retained :=
  (P.residual (K.stable ℓ) S.L S.hp (positiveOnes 1)).kids 0

def move (x : PositiveLengths 1) : Profile (retained K P) where
  L := ((P.residual (K.stable ℓ) U.L U.nonneg x).kids 0).L
  nonneg := ((P.residual (K.stable ℓ) U.L U.nonneg x).kids 0).hp
  mask i := by
    let c := node P
    change inherited K.extend.D c S.L (positiveOnes 1).val ((P.perm c).symm i) = 0 ↔
      inherited K.extend.D c U.L x.val ((P.perm c).symm i) = 0
    unfold inherited
    cases (Fintype.equivFin (K.extend.D.Boundary c)).symm ((P.perm c).symm i) with
    | inl d => exact U.mask d.val
    | inr d => exact iff_of_false one_ne_zero (x.property d.val.1).ne'

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
