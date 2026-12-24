import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockCore

/-! Realize each stock axis in the parent with its exact deck word. -/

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


local notation "hz" c:max =>
  GlobalFactory.lift_mem l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "dim" c:max => pantsDimension ((Q).genus c) ((Q).boundaryCount c)
local notation "stock" c:max =>
  actualWPPants ((Q).genus c) ((Q).boundaryCount c) (K.stable l c)

def vertex (c : Fin (Q).components) : Vertex Γ K.axis :=
  ConnectedComponents.mk ⟨z c,by rw [← prescribedNativeTuple_cutOpen Γ l K.axis]; exact hz c⟩

local notation "v" c:max => vertex l K c

theorem through (c : Fin (Q).components) :
    z c ∈ CutTree.componentRegion Γ K.axis (v c) :=
  ⟨by rw [← prescribedNativeTuple_cutOpen Γ l K.axis]; exact hz c,rfl⟩

theorem region (c : Fin (Q).components) :
    FiniteCut.cutComponent l.group F (z c) = CutTree.componentRegion Γ K.axis (v c) :=
  prescribedNativeTuple_chamber_eq Γ l K.axis (v c) (through l K c)

variable (P : Enumeration (K.data l) k) (M : Markings l K P)

theorem embed_stock (c : Fin (Q).components) :
    ∃ C : Fin (dim c) → PSLAxis Γ, IsSimpleCut Γ C ∧
      ∀ i, range (C i).axis ⊆ FiniteCut.cutComponent l.group F (z c) ∧
        (C i).deck = (embed M c) ((stock c).axis i).deck := by
  let U := componentSurface Γ K.axis (v c)
  have hUV := prescribedNativeTuple_cutSurface_group Γ l K.axis (v c) (through l K c)
  have hC := native_cofinite_pieceDomain_eq_core S.Source l κ hs hd (z c) (hz c)
  have hk : Convex ℝ (klein '' CoreCover.coreDomain (Deck (G c))) := by
    rw [←hC]
    exact pieceDomain_klein_convex l.group F (z c)
  obtain ⟨b,hb,hb'⟩ := core_cut (M c) (stock c).axis
    ⟨(stock c).simple,(stock c).disjoint⟩ U hUV.symm hk
  have hInside (i) : range (b i).axis ⊆ FiniteCut.cutComponent l.group F (z c) := by
    have h := (hb' i).1
    rw [←hC,pieceDomain_interior_eq_component l.group F (z c) (hz c)] at h
    exact h
  obtain ⟨C,hC,hC'⟩ := actual_simple_chamber_axes_embed_in_parent Γ K.axis (v c) b hb
    (fun i => by rw [←region]; exact hInside i)
  refine ⟨C,hC,fun i => ⟨?_,?_⟩⟩
  · rw [(hC' i).1]
    exact hInside i
  · exact Subtype.ext ((hC' i).2.2.trans (hb' i).2)

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
