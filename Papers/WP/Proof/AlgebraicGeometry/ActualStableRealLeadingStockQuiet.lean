import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockLayer

/-! Every parent cuff outside a given child avoids that child's open chamber. -/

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

variable (D : S.Decomposition) (U : Aligned l K P M D)
local notation "slot" c:max => (fun j : Fin (dim c) => own c j)

open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

include U in
theorem Aligned.spare (c : Fin (Q).components) (i : Fin (pantsDimension S.g S.n))
    (hne : i ∉ range (slot c)) :
    ∀ u ∈ CutTree.componentRegion Γ K.axis (v c),
      Representation.projection Γ u ∉ pslAxisTrace Γ (D.axis i) := by
  obtain ⟨e,rfl⟩ := (K.slot l).symm.surjective i
  intro u hu h
  rcases e with j|⟨d,j⟩
  · rw [U.neck] at h
    exact hu.1 (mem_iUnion.mpr ⟨j,h⟩)
  · have hcd : c ≠ d := by
      intro he
      subst d
      exact hne ⟨j,rfl⟩
    rw [U.internal] at h
    rw [←region] at hu
    have hm : Representation.projection Γ u ∈
        liftHomeomorph Γ l '' ambientComponentImage l.group F (z c) :=
      ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have h0 := original_distinct_coarse_chamber_images_disjoint l.group κ hi hs hd hf β c d hcd
    have h1 := Set.disjoint_image_of_injective (liftHomeomorph Γ l).injective h0
    exact Set.disjoint_left.mp h1 hm (image l K P M d j h)

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
