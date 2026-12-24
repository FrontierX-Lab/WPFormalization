import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ChosenShoreRegionReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ChosenShorePhysicalCircleReadout

/-! A marked actual compact-core end reads its labelled new chamber
through the local punctured-disk coordinates of its original shore. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.PushIn

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => ConvexDomain.boundary Γ C
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "q" c:max => cuspClassShift Γ c
local notation "a" c:max => cuspCutHeight (q c) (outerDepth Δ F z hz)
local notation "b" c:max => cuspCutHeight (q c) (finiteCutCoreDepth Δ F z hz)
local notation "Cylinder" c:max => actualCylinderInclusion Γ (cuspClassPrimitive Γ c).val
  (cuspClassFrame Γ c) (q c) (cuspClassFrame_form Γ c)
local notation "signature" k:max => finiteCutSideEmbedding Δ F hs hd z hz k

/-- An original compact-core label has the given new native location.
For a physical label this keeps its unchanged class and signed half-side. -/
def OriginalShoreEndReadsVertex
    (F' : Finset (Classes.Primitive Δ))
    (hS' : ∀ c ∈ F', InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hD' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (m : markedIndex Δ F z) (d : Components Δ F') : Prop :=
    match m with
    | .inl s => ∀ hk : (signature s).1.val ∈ F',
        ((globalSideEquiv Δ F' hS' hD').symm (⟨(signature s).1.val,hk⟩,(signature s).2)).1 = d
    | .inr c => cuspVertex Δ F' (finiteCutCuspClassMap Δ F z hz c) = d

/-- The exact new native vertex of a specified old end is read from its
actual compact-core marked circle, for both possible kinds of end. -/
theorem original_marked_shore_end_reads_new_native_vertex
    (v : ConnectedComponents B) {W : Set (OrbitSurface Δ)}
    (J : actualRetainedPantsSet Δ F z v → W) (E : W → TwicePuncturedDisk)
    (hJ : ∀ p, (J p).val = closedPieceAmbientMap Δ F z p.val)
    (f : C(Ke,ℂ)) (P : Space Γ C ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ))
    (hF : ∀ p, (E (J p)).val = f (P p.val).val)
    (hFixed : ∀ p ∈ B, (P p).val.val = p)
    (hP : ∀ c, ∀ r : AddCircle (q c) × Ici (a c),
      (P (outerTailPoint Δ F z hz c r)).val.val.val = (Cylinder c) (r.1,heightCompress (a c) (b c) r.2.val))
    (F' : Finset (Classes.Primitive Δ))
    (hS' : ∀ c ∈ F', InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hD' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (m : markedIndex Δ F z) (d : Components Δ F') (U : Set ℂ) (hU : IsOpen U)
    (hMark : f (markedCircleMap Δ F hs hd z hz hf ⟨m,0⟩) ∈ U)
    (hRegion : ∀ p : W, (E p).val ∈ U → p.val ∈ componentImage Δ F' d) :
    OriginalShoreEndReadsVertex Δ F z hz hs hd F' hS' hD' m d := by
  cases m with
  | inl s =>
    intro hk
    exact actual_marked_physical_circle_region_reads_new_vertex Δ F z hz hf hs hd v J E hJ f P hF hFixed
      F' hS' hD' s hk d U hU hMark hRegion
  | inr c =>
    exact actual_marked_shore_disk_region_reads_cusp_vertex Δ F z hz hf hs hd v J E hJ f P hF hP c 0 F'
      d U hU hMark hRegion

#print axioms original_marked_shore_end_reads_new_native_vertex

end WP.V5.BoundaryRelabelProposal
