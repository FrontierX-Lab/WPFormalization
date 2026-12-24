import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingEnumeration

/-! Fix one actual geometric marking on each indexed chamber, for every neck length. -/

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

variable {k : ℕ}
local notation "kids" P:max x:max => (P).family (K.stable l) S.L S.hp x
local notation "res" P:max x:max => (P).residual (K.stable l) S.L S.hp x

def positiveOnes (r : ℕ) : PositiveLengths r := ⟨fun _ => 1,fun _ => zero_lt_one⟩

abbrev Markings (P : Enumeration (K.data l) k) :=
  ∀ c, ChildMarking S.Source l κ hi hs hd hf S.P c
    ((kids P (positiveOnes r)) c) (P.perm c)

theorem has_markings (P : Enumeration (K.data l) k) : Nonempty (Markings l K P) := by
  exact ⟨fun c => (child_marking S.Source l κ hi hs hd hf S.P c
    ((kids P (positiveOnes r)) c) rfl (P.perm c)).some⟩

def componentParts (hD : A.D = K.data l) (P : Enumeration (K.data l) k)
    (x : PositiveLengths r) : Parts A.D (res P x).kids :=
  hD.symm ▸ P.parts (K.stable l) S.L S.hp x

def restrictFamily (C : A.Rim) (ha : C.axis = K.axis)
    (P : Enumeration (K.data l) k) (M : Markings l K P)
    (x : PositiveLengths r) (ρ : S.Reps) (hρ : (A.read (BorderedWP.toMarkedClass ρ)).1 = x) :
    ∀ i, ((res P x).kids i).Reps :=
  fun i =>
    let c := (res P x).pick i
    childRep l K A C ha x c ((kids P x) c) (P.perm c) (M c)
      (P.lengths (K.stable l) S.L S.hp x c) ρ hρ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
