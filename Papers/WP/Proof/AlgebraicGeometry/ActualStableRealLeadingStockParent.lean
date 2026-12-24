import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockJoin

/-! Choose a single completion carrying every stock child chart. -/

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

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Stock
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
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m₀" c:max => orderedNativeMixedLift S.Source l κ hi hs hd hf β c
local notation "V₀" c:max => originalNativeRegluingChamber S.Source l S.P κ hi hs hd hf c
local notation "Ω" c:max => FiniteCut.pieceGroup l.group F (z c)
local notation "hSub" c:max =>
  original_finite_cut_deck_inclusion S.Source l F (z c) (G c) (m₀ c) rfl
local notation "embed" M:max c:max => markedChamberDeckEmbedding (M c) (hSub c)

variable {k : ℕ}
local notation "kids" P:max x:max => (P).family (K.stable l) S.L S.hp x
local notation "res" P:max x:max => (P).residual (K.stable l) S.L S.hp x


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

structure Aligned (E₀ : S.Decomposition) : Prop where
  neck : ∀ i, E₀.axis (keep i) = K.axis i
  internal : ∀ c j, E₀.axis (own c j) = (B c) j

theorem aligned : ∃ E₀, Aligned l K P M E₀ := by
  obtain ⟨E₀,hN,hB⟩ := join l (fun c : Fin (Q).components => dim c)
    K.axis K.simple (inserted l K P M)
    (fun c => (embed_stock l K P M c).choose_spec.1)
    (cross l K P M) (siblings l K P M) (K.slot l)
  exact ⟨E₀,hN,hB⟩

theorem parent (K : NeckCut S r w) (P : Enumeration K.extend.D k) :
    let R := S.Source
    let t := classicalLift (Deck R.val) R.val.property.2
    let _ : DiscreteTopology t.group := classicalLift_discrete (Deck R.val) R.val.property.2
    let _ : IsCancelSMul t.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
    ∃ (E₀ : K.Completion) (M : Markings t K P), Aligned t K P M E₀.val := by
  intro R t hD hF
  let M := (has_markings t K P).some
  obtain ⟨E₀,hE⟩ := aligned t K P M
  exact ⟨⟨E₀,fun i => (hE.neck i).trans ((K.extends_axes t).choose_spec i).symm⟩,M,hE⟩

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
