import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ChosenShorePhysicalVertexReadout

/-! Read the true new fine vertex of a chosen physical end from the
actual marked compact-core circle of the removed shore chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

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
local notation "signature" k:max => finiteCutSideEmbedding Δ F hs hd z hz k

/-- The new fine vertex formula uses the exact signed retained native
class of the actual physical circle, with the original angular zero section. -/
theorem actual_marked_physical_circle_region_reads_new_vertex
    (v : ConnectedComponents B) {W : Set (OrbitSurface Δ)}
    (J : actualRetainedPantsSet Δ F z v → W) (E : W → TwicePuncturedDisk)
    (hJ : ∀ p, (J p).val = closedPieceAmbientMap Δ F z p.val)
    (f : C(Ke,ℂ)) (P : Space Γ C ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ))
    (hF : ∀ p, (E (J p)).val = f (P p.val).val)
    (hFixed : ∀ p ∈ B, (P p).val.val = p)
    (F' : Finset (Classes.Primitive Δ))
    (hS' : ∀ c ∈ F', InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hD' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (k : ConnectedComponents B) (hk : (signature k).1.val ∈ F')
    (d : Components Δ F') (U : Set ℂ) (hU : IsOpen U)
    (hMark : f (markedCircleMap Δ F hs hd z hz hf ⟨Sum.inl k,0⟩) ∈ U)
    (hRegion : ∀ p : W, (E p).val ∈ U → p.val ∈ componentImage Δ F' d) :
    ((globalSideEquiv Δ F' hS' hD').symm (⟨(signature k).1.val,hk⟩,(signature k).2)).1 = d := by
  let i := boundaryComponentLift Δ F hs hd z hz k
  let c := i.val.1.val
  let γ := i.val.2
  have hSig : (i.val.1,cutLiftSide Δ z c γ) = signature k := by
    have h := (catalog_signature Δ F hs hd z hz i).symm
    rwa [boundaryComponentLift_spec Δ F hs hd z hz k] at h
  let x := cutLiftAxis Δ c γ 0
  have hx : x ∈ axisLift Δ c γ := (cutLiftAxis_range Δ c γ) ▸ mem_range_self 0
  let p₀ := (physicalCircle Δ F hs hd z hz k 0).val
  let p : Space Γ C := p₀.val
  have hp : p.val = OrbitSurface.projection Γ x := physicalCircle_parameter Δ F hs hd z hz k 0
  have hP : (P p).val = markedCircleMap Δ F hs hd z hz hf ⟨Sum.inl k,0⟩ := by
    apply Subtype.ext
    exact hFixed p p₀.property
  have hc : (signature k).1.val = c := (congrArg (fun j : F × Bool => j.1.val) hSig).symm
  have hb : (signature k).2 = cutLiftSide Δ z c γ := (congrArg Prod.snd hSig).symm
  have h := actual_marked_shore_disk_region_reads_physical_vertex Δ F z hz hf hs hd v J E hJ f P hF
    F' hS' hD' c i.val.1.property (hc ▸ hk) (cutLiftSide Δ z c γ) γ i.property rfl x hx p hp d U hU
    (hP.symm ▸ hMark) hRegion
  subst_vars
  simpa only [hc,hb] using h

#print axioms actual_marked_physical_circle_region_reads_new_vertex

end WP.V5.BoundaryRelabelProposal
