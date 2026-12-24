import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingChildAdmissible

/-! The actual chamber maps are admitted on every matching fixed slice. -/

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
variable {S : Fixed} {w : S.Words} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {r : ℕ}
  (K : NeckCut S r w)
open MeasureTheory
variable {E : Type} [MeasurableSpace E] {μ : Measure E}
variable {V : LengthView μ r} {pr : ℝ × ℝ → E} (A : Adapted S V w pr)

local notation "Γ" => S.Source.val
local notation "κ" => prescribedNativeTuple S.Source.val l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint S.Source.val l K.axis K.simple
local notation "hi" => (hκ).1
local notation "hs" => (hκ).2.1
local notation "hd" => (hκ).2.2
local notation "hf" => actual_reference_native_finite_area S.Source l
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m₀" c:max => orderedNativeMixedLift S.Source l κ hi hs hd hf β c
local notation "I" c:max => originalNativeRegluingStabilizer S.Source l S.P κ hi hs hd hf c
local notation "V₀" c:max => originalNativeRegluingChamber S.Source l S.P κ hi hs hd hf c
local notation "Ω" c:max => FiniteCut.pieceGroup l.group F (z c)
local notation "hSub" c:max =>
  original_finite_cut_deck_inclusion S.Source l F (z c) (G c) (m₀ c) rfl
local notation "embed" M:max c:max => markedChamberDeckEmbedding (M c) (hSub c)

omit [DiscreteTopology l.group] in
theorem native_lengths (C : A.Rim) (hK : C.axis = K.axis)
    (x : PositiveLengths r) (ρ : S.Reps) (hρ : (A.read (BorderedWP.toMarkedClass ρ)).1 = x)
    (j : Fin r) : physicalLength (ρ.val.hom (a j).deck) = x.val j := by
  have hw : pslConjugateOrInverse (K.axis j).deck (a j).deck :=
    (referenceWordClass_eq_iff _ _).mp
      (original_referenceWordClass_native_axis S.Source.val l (K.axis j)).symm
  rw [markedPhysicalLength_eq_of_signed_conjugate ρ.val hw,← hK,← hρ,A.read_at,C.base]
  exact (C.F.actualLength ρ (A.index j)).symm

def childRep (C : A.Rim) (hK : C.axis = K.axis) (x : PositiveLengths r)
    (c : Fin (Q).components) (Z : Fixed) (idx : Fin ((Q).boundaryCount c) ≃ Fin Z.n)
    (M : ChildMarking S.Source l κ hi hs hd hf S.P c Z idx)
    (hL : Z.L ∘ idx = inherited Q c S.L x.val)
    (ρ : S.Reps) (hρ : (A.read (BorderedWP.toMarkedClass ρ)).1 = x) : Z.Reps :=
  ⟨_,child_admissible (S := S) l κ hi hs hd hf c Z idx M x.val ρ
    (native_lengths l K A C hK x ρ hρ) hL⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
