import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockEmbed

/-! Sibling chambers have disjoint projected traces. -/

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

def inserted (c : Fin (Q).components) := (embed_stock l K P M c).choose

local notation "B" c:max => inserted l K P M c

theorem word (c : Fin (Q).components) (j : Fin (dim c)) :
    ((B c) j).deck = (embed M c) ((stock c).axis j).deck :=
  ((embed_stock l K P M c).choose_spec.2 j).2

theorem inside (c : Fin (Q).components) (j : Fin (dim c)) :
    range ((B c) j).axis ⊆ CutTree.componentRegion Γ K.axis (v c) := by
  rw [←region]
  exact ((embed_stock l K P M c).choose_spec.2 j).1

theorem cross (c : Fin (Q).components) (j : Fin (dim c)) (i : Fin r) :
    Disjoint (pslAxisTrace Γ (K.axis i)) (pslAxisTrace Γ ((B c) j)) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨x,hx,rfl⟩
  exact (inside l K P M c j hx).1 (mem_iUnion.mpr ⟨i,h⟩)

open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

theorem image (c : Fin (Q).components) (j : Fin (dim c)) :
    pslAxisTrace Γ ((B c) j) ⊆
      liftHomeomorph Γ l '' ambientComponentImage l.group F (z c) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,⟨x,((embed_stock l K P M c).choose_spec.2 j).1 hx,rfl⟩,rfl⟩

theorem siblings (c d : Fin (Q).components) (h : c ≠ d)
    (i : Fin (dim c)) (j : Fin (dim d)) :
    Disjoint (pslAxisTrace Γ ((B c) i)) (pslAxisTrace Γ ((B d) j)) := by
  have h0 := original_distinct_coarse_chamber_images_disjoint l.group κ hi hs hd hf β c d h
  have h1 := Set.disjoint_image_of_injective (liftHomeomorph Γ l).injective h0
  exact h1.mono (image l K P M c i) (image l K P M d j)

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
