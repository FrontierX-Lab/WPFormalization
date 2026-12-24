import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingChartLabel

/-! Read the trinion automatically from the old cusp, for every child marking. -/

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

def OrderedCharts (j : Fin S.n) (C : A.Rim) (ha : C.axis = K.axis) (hD : A.D = K.data l)
    (x : PositiveLengths r) (o : Description) : Prop :=
  ∃ (m : ℕ) (P : Enumeration (K.data l) m) (M : Markings l K P),
    P.index P.root = (K.data l).cuspVertex j ∧
    o = labelsOf (res P x).kids x ∧
    ∀ (ρ : S.Reps)
      (hρ : (A.read (BorderedWP.toMarkedClass ρ)).1 = x),
      (A.read (BorderedWP.toMarkedClass ρ)).2.2 =
        (componentParts l K A hD P x).assemble
          (fun i => BorderedWP.toMarkedClass (restrictFamily l K A C ha P M x ρ hρ i))

theorem OrderedCharts.slice {C : A.Rim} {ha : C.axis = K.axis} {hD : A.D = K.data l}
    {x : PositiveLengths r} {o : Description} {j : Fin S.n}
    (h : OrderedCharts l K A j C ha hD x o) (hb : Trinion.Based K)
    (hp : pslConjugateOrInverse (S.P.generator j) K.a) :
    SliceCharts l K A C ha hD x o := by
  obtain ⟨m,P,M,hc,he,hr⟩ := h
  let c := P.index P.root
  exact ⟨m,P,M,Trinion.chart_label l K j hb hp c hc ((kids P (positiveOnes r)) c)
    (P.perm c) (M c),he,hr⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
