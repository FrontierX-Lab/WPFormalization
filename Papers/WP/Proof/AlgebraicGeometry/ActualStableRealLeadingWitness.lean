import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingAlteredLifts

/-! From the original restricted representations to the measured marked child action. -/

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

def Witness (x : PositiveLengths r) (o : Description) : Prop :=
  ∃ (Y : Fin (Q).components → Fixed) (idx : ∀ c, Fin ((Q).boundaryCount c) ≃ Fin (Y c).n)
    (M : ∀ c, ChildMarking S.Source l κ hi hs hd hf S.P c (Y c) (idx c))
    (c : Fin (Q).components) (m : ℕ) (R : Residual Y m) (B : Parts A.D R.kids),
    (∀ j, (Q).genus j = (Y j).g) ∧ (Y c).g = 0 ∧ (Y c).n = 3 ∧
    (∃ u v, label ((embed M c) u) ((embed M c) v) = w) ∧
    o = labelsOf R.kids x ∧
    ∀ ρ : S.Reps, (A.read (BorderedWP.toMarkedClass ρ)).1 = x →
      ∃ τ : ∀ i, (R.kids i).Reps,
        (∀ i, (τ i).val = restrictMarkedHolonomy (embed M (R.pick i)) ρ.val) ∧
        (A.read (BorderedWP.toMarkedClass ρ)).2.2 =
          B.assemble (fun i => BorderedWP.toMarkedClass (τ i))

theorem measurements (i₀ : Fin r) (C : A.Rim) (ha : C.axis = K.axis) (Y : E → Description)
    (h : ∀ x, Witness l K A x (Y (V.read x))) : C.Measures Y := by
  have hw (i : Fin r) : pslConjugateOrInverse (K.axis i).deck (a i).deck :=
    (referenceWordClass_eq_iff _ _).mp
      (original_referenceWordClass_native_axis S.Source.val l (K.axis i)).symm
  intro x
  obtain ⟨Z,idx,M,c,m,R,B,hg,ht,hn,hb,he,hc⟩ := h x
  obtain ⟨U,hU⟩ := native_restriction (S := S) l κ hi hs hd hf i₀ Z idx hg M c ht hn hb
  have hR : U.Compatible R A x B := by
    intro ρ hρ
    obtain ⟨τ,hτ,hh⟩ := hc ρ hρ
    exact ⟨τ,fun i => by rw [hU]; exact hτ i,hh⟩
  have ht' (i : Fin r) : pslConjugateOrInverse (C.axis i).deck (a i).deck := by
    rw [ha]
    exact hw i
  exact ⟨m,R.kids,B,he,⟨U.signed_restriction R x B hR C ht' (K.rebase hsimple hw) rfl⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
