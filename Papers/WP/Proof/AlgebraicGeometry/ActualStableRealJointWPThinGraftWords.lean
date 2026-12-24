import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftRead

/-! The literal chamber inclusion reads every child word length on the original surface. -/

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
def carry {T : Fixed} (f : Deck T.Source.val →* Deck S.Source.val) :
    T.Words → S.Words :=
  Quotient.lift (fun p : Deck T.Source.val × Deck T.Source.val => label (f p.1) (f p.2))
    (by
      rintro p q ⟨d,h,h'⟩
      exact label_eq.mpr ⟨f d,by rw [h,map_mul,map_mul,map_inv],
        by rw [h',map_mul,map_mul,map_inv]⟩)

variable (P : Enumeration (K.data l) 1) (M : Markings l K P)

local notation "c₀" => P.index (P.root.succAbove 0)
local notation "T₀" => ((res P (positiveOnes r)).kids 0)

def liftWords : (T₀).Words → S.Words :=
  carry (T := T₀) (embed M c₀)

theorem sewn_read (C : A.Rim) (ha : C.axis = K.axis) (hD : A.D = K.data l)
    {x : PositiveLengths r} (h : Reads l K A C ha hD P M x)
    (u : twists (res P x).kids r) (v : (T₀).Words) :
    lengths (A.sewn x (componentParts l K A hD P x) u) (liftWords l K P M v) =
      lengths (u.2 0) v := by
  let D := componentParts l K A hD P x
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (A.sewn x D u)
  have he : A.read (BorderedWP.toMarkedClass ρ) = (x,D.parameters u) := by
    rw [show BorderedWP.toMarkedClass ρ = A.sewn x D u from hρ,A.read_sewn]
  have hx : (A.read (BorderedWP.toMarkedClass ρ)).1 = x := congrArg Prod.fst he
  let τ := restrictFamily l K A C ha P M x ρ hx
  have hh : u.2 = fun i => BorderedWP.toMarkedClass (τ i) := by
    apply D.assemble_injective
    exact (congrArg (fun y => y.2.2) he.symm).trans (h ρ hx)
  change lengths (A.sewn x D u) _ = _
  rw [hh,← hρ]
  induction v using Quotient.inductionOn with
  | _ b =>
    let f := embed M c₀
    change physicalLength (ρ.val.hom (f b.2 * f b.1)) =
      physicalLength (ρ.val.hom (f (b.2 * b.1)))
    rw [map_mul f]

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
