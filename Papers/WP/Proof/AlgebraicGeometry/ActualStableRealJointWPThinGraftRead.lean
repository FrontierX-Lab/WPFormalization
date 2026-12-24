import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftLayer

/-! Use one fixed stock embedding for every positive neck vector. -/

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
open Trinion.Stock WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements

def Reads (C : A.Rim) (ha : C.axis = K.axis) (hD : A.D = K.data l)
    (P : Enumeration (K.data l) k) (M : Markings l K P) (x : PositiveLengths r) : Prop :=
  ∀ (ρ : S.Reps) (hρ : (A.read (BorderedWP.toMarkedClass ρ)).1 = x),
    (A.read (BorderedWP.toMarkedClass ρ)).2.2 =
      (componentParts l K A hD P x).assemble
        (fun i => BorderedWP.toMarkedClass (restrictFamily l K A C ha P M x ρ hρ i))

local notation "hz" c:max =>
  GlobalFactory.lift_mem l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "dim" c:max => pantsDimension ((Q).genus c) ((Q).boundaryCount c)
local notation "stock" c:max =>
  actualWPPants ((Q).genus c) ((Q).boundaryCount c) (K.stable l c)

local notation "v" c:max => vertex l K c
variable (P : Enumeration (K.data l) k) (M : Markings l K P)

local notation "B" c:max => inserted l K P M c
local notation "keep" i:max => (K.slot l).symm (.inl i)
local notation "own" c:max j:max => (K.slot l).symm (.inr ⟨c,j⟩)

variable (D : S.Decomposition) (U : Aligned l K P M D)
local notation "slot" c:max => (fun j : Fin (dim c) => own c j)

open BorderedWP (toMarkedClass)
variable (C₀ : BorderedWP.ClassicalFNCoordinates D S.L)
local notation "B₀" => cutFNPositiveCoordinates (K.data l) (K.slot l)
local notation "level" x:max => {p : PositiveFNDomain S.g S.n | ((B₀) p).1 = x}

include U in
theorem fixed_read
    (h : ∀ y : S.X, V.read (fnRead D C₀ (K.data l) (K.slot l) y).1 =
      pr (readWords (S := S) y w)) :
    let A₀ := fromPants C₀ (K.slot l) h
    ∀ (R : ∀ O : Offsets S, (O.changed A₀).Rim) (hq : ∀ O, (R O).axis = K.axis)
      (x : PositiveLengths r), ∃ O : Offsets S,
      Reads l K (O.changed A₀) (R O) (hq O) rfl P M x := by
  intro A₀ R hq x
  have he (O : Offsets S) (y : S.X) :
      (O.changed A₀).read y = (B₀) (O.apply (C₀.chart y)) := by
    change (B₀) (O.apply ((B₀).symm ((B₀) (C₀.chart y)))) = _
    rw [MeasurableEquiv.symm_apply_apply]
  have hLen (O : Offsets S) (y : S.X) :
      ((O.changed A₀).read y).1 = ((B₀) (C₀.chart y)).1 := by
    rw [he]
    rfl
  let O₀ : Offsets S := ⟨fun _ => 0,measurable_const,fun _ => 1,fun _ => Or.inl rfl⟩
  let u (c : Fin (Q).components) (ρ : S.Reps)
      (hρ : C₀.chart (toMarkedClass ρ) ∈ level x) :=
    childRep l K (O₀.changed A₀) (R O₀) (hq O₀) x c ((kids P x) c) (P.perm c) (M c)
      (P.lengths (K.stable l) S.L S.hp x c) ρ ((hLen O₀ _).trans hρ)
  obtain ⟨O,hO⟩ := Aligned.compute l K P M D U C₀ x u (fun _ _ _ => rfl)
  refine ⟨O,?_⟩
  intro ρ hρ
  have hρ' : C₀.chart (toMarkedClass ρ) ∈ level x := (hLen O _).symm.trans hρ
  refine reassemble (componentParts l K (O.changed A₀) rfl P x) _ _ ?_
  intro i
  rw [he]
  exact hO ρ hρ' ((res P x).pick i)

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
