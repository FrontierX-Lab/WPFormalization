import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CoreFunnelCompression
import Papers.WP.Proof.Geometry.ActualFiniteCutNeckPush
import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCircleSum

/-! The entire actual target quotient is the interior of its exact
compact marked cut core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge FiniteCut PhysicalCuspLabels FiniteCut.CuspPush

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "B" => boundary D C
local notation "N" => neckSet Δ F z hz hf hs hd
local notation "M" => markedCoreBoundary Δ F hs hd z hz hf

/-- The whole actual quotient is homeomorphic to the literal compact
marked core with both the geodesic cuffs and the cusp necks removed. -/
theorem actual_target_quotient_openCore :
    Nonempty (OrbitSurface D ≃ₜ (Mᶜ : Set K)) := by
  let hI := pieceDomain_invariant Δ F z
  let hC := pieceDomain_closed Δ F z
  let hConv := pieceDomain_geodesicallyConvex Δ F z
  let hGeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  let hB := finiteCutBoundary_compact Δ F hs hd z hz
  let hZ := component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
  obtain ⟨H,_⟩ := exists_actual_core_funnel_compression D C hI hC hConv hGeo hB z hZ
  let A : interior (imageDomain D C) ≃ₜ (Bᶜ : Set (Space D C)) := {
    toFun x := ⟨⟨x.val,interior_subset x.property⟩,
      (mem_interior_iff_notMem_frontier (interior_subset x.property)).mp x.property⟩
    invFun x := ⟨x.val.val,
      (mem_interior_iff_notMem_frontier x.val.property).mpr x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  obtain ⟨_,_,_,P,_,hFix,_⟩ := exists_original_neck_push Δ F z hz hf hs hd
  have hPres (p : Space D C) : p ∈ B ↔ (P p).val.val ∈ B := by
    constructor
    · intro hp
      rw [hFix p hp]
      exact hp
    · intro hp
      let q := (P p).val.val
      have hEq : P q = P p := Subtype.ext (Subtype.ext (hFix q hp))
      exact (P.injective hEq) ▸ hp
  let Q : (Bᶜ : Set (Space D C)) ≃ₜ {q : (Nᶜ : Set K) // q.val.val ∉ B} :=
    P.subtype (fun p => not_congr (hPres p))
  have hPhysical (p : K) : p ∈ range (corePhysicalPoint Δ F hs hd z hz hf) ↔ p.val ∈ B := by
    constructor
    · rintro ⟨b,rfl⟩
      exact b.property
    · intro hp
      exact ⟨⟨p.val,hp⟩,Subtype.ext rfl⟩
  have hMark (p : K) : p ∉ M ↔ p ∉ N ∧ p.val ∉ B := by
    change p ∉ range (corePhysicalPoint Δ F hs hd z hz hf) ∪ N ↔ _
    rw [mem_union,not_or,hPhysical,and_comm]
  let E : {q : (Nᶜ : Set K) // q.val.val ∉ B} ≃ₜ (Mᶜ : Set K) := {
    toFun q := ⟨q.val.val,(hMark q.val.val).mpr ⟨q.val.property,q.property⟩⟩
    invFun q := ⟨⟨q.val,((hMark q.val).mp q.property).1⟩,((hMark q.val).mp q.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact ⟨H.trans (A.trans (Q.trans E))⟩

end WP.V5.Local.MarkedReference
