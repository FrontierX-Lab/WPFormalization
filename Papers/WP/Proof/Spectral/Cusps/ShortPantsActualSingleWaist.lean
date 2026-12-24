import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Seam
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion
import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface

/-! The unique physical geodesic boundary of an actual cut component
has its original ambient primitive and the same intrinsic primitive length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut Axial
open WP.V5.Stage1.CoreDoubleSeam

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "G" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary G C

set_option maxHeartbeats 3800000 in
-- The recovery identifies the ambient and intrinsic carriers of the same physical waist.
include hs hd hz in
/-- Recover the single genuine waist, its whole ambient and intrinsic
boundary traces, and its unchanged primitive length from the cut itself. -/
theorem actual_single_boundary_cut_waist
    (hOne : Nat.card (ConnectedComponents B) = 1) :
    ∃ (c : Classes.Primitive Δ) (q : Classes.Primitive G),
      c ∈ F ∧ (B).Nonempty ∧ (frontier (ambientComponentImage Δ F z) = Classes.trace Δ c) ∧
      domainClassTrace G C q = B ∧ Classes.length G q = Classes.length Δ c := by
  classical
  have hComponents := Nat.card_eq_one_iff_unique.mp hOne
  let : Subsingleton (ConnectedComponents B) := hComponents.1
  obtain ⟨k⟩ := hComponents.2
  obtain ⟨i,_hi⟩ := boundaryCutLiftComponent_surjective Δ F hs hd z hz k
  let c := i.val.1.val
  let γ := i.val.2
  let P := liftFrame Δ c γ
  have hL : axisLift Δ c γ ⊆ frontier C := i.property
  have hP : range (conjugateAxis P) ⊆ frontier C := by
    rw [← axisLift_eq_normalized]
    exact hL
  have hInv := pieceDomain_invariant Δ F z
  have hCl := pieceDomain_closed Δ F z
  have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  let b := boundaryCutLiftPoint Δ F z i
  have hB : (B).Nonempty := ⟨b.val,b.property⟩
  have hAll (a : B) : a ∈ boundaryLineTrace G C hInv hCl P := by
    rw [boundaryLineTrace_eq_component G C hInv hCl hgeo P hP b
      (boundaryCutLiftPoint_mem_trace Δ F z i)]
    exact (ConnectedComponents.coe_eq_coe'.mp
      (Subsingleton.elim (ConnectedComponents.mk a) (ConnectedComponents.mk b)))
  let q := originalBoundaryPrimitive Δ F hs hd z hz c i.val.1.property γ hL
  have hq : Classes.trace G q = OrbitSurface.projection G '' axisLift Δ c γ := by
    change Classes.trace G (Classes.classOf G
      (cutLiftPrimitiveAxis Δ F hs hd z hz c i.val.1.property γ hL)) = _
    rw [Classes.trace_classOf]
    exact congrArg (fun S => OrbitSurface.projection G '' S) (cutLiftAxis_range Δ c γ)
  have hForall (x : ℍ) (hx : x ∈ frontier C) :
      OrbitSurface.projection G x ∈ OrbitSurface.projection G '' axisLift Δ c γ := by
    let a := boundaryProjection G C hInv hCl ⟨x,hx⟩
    obtain ⟨t,ht⟩ := (boundaryLineTrace_mem_iff G C hInv hCl P hP a).mp (hAll a)
    exact ⟨conjugateAxis P t,(axisLift_eq_normalized Δ c γ).symm ▸ mem_range_self t,ht⟩
  have hIntrinsic : domainClassTrace G C q = B := by
    rw [domainClassTrace,hq,boundary]
    congr 1
    rw [← WP.V5.Stage1.CompactCoreBoundary.projected_frontier_eq G C hInv]
    apply Set.Subset.antisymm (image_mono hL)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact hForall x hx
  have hAmbient : frontier (ambientComponentImage Δ F z) = Classes.trace Δ c := by
    rw [RegionCompletion.frontier_ambientComponentImage Δ F z hz hs hd,
      ← projection_axisLift Δ c γ]
    apply Set.Subset.antisymm _ (image_mono hL)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hEq⟩ := hForall x hx
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff G y x).mp hEq
    let a' : Δ := ⟨a.val,pieceGroup_le Δ F z a.property⟩
    exact ⟨y,hy,(OrbitSurface.projection_eq_iff Δ y x).mpr ⟨a',ha⟩⟩
  have hLen : Classes.length G q = Classes.length Δ c := by
    dsimp only [q,originalBoundaryPrimitive]
    rw [Classes.length_classOf]
    rfl
  exact ⟨c,q,i.val.1.property,hB,hAmbient,hIntrinsic,hLen⟩

end WP.V5.Spectral.ShortPantsResidual
