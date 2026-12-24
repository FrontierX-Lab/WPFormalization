import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberLabelledComparison

/-! The specified compact comparison extends also over all original
outward cylinders. Its closed convex chamber remains the literal original
closed carrier in that complete quotient. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Topology WP.Topology.StandardOrientable

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)

variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F' : Finset (Classes.Primitive Λ))
  (hs' : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd' : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Λ c) (Classes.trace Λ d))
  (z' : ℍ) (hz' : z' ∈ cutOpen Λ F') (hf' : OrbitSurface.area Λ univ ≠ ⊤)

local notation "D" => pieceGroup Δ F z
local notation "D'" => pieceGroup Λ F' z'
local notation "C" => pieceDomain Δ F z
local notation "C'" => pieceDomain Λ F' z'
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "K'" => finiteCutCompactCore Λ F' z' hz'
local notation "M" => markedCoreBoundary Δ F hs hd z hz hf
local notation "M'" => markedCoreBoundary Λ F' hs' hd' z' hz' hf'
local notation "J" => markedIndex Δ F z
local notation "J'" => markedIndex Λ F' z'
local notation "S" => actualTargetClosedCylinderEnds Δ F hs hd z hz
local notation "S'" => actualTargetClosedCylinderEnds Λ F' hs' hd' z' hz'
local notation "U" => range (Sum.inr : ParabolicCuspClass D → J)
local notation "U'" => range (Sum.inr : ParabolicCuspClass D' → J')

/-- Exact extension of the supplied true labelled compact comparison to
the two actual complete quotients, retaining the true closed chamber
and every specified original cusp or outward funnel. -/
theorem native_completed_chambers_homeomorph_of_compact_labels
    (β : J ≃ J') (hβ : β '' U = U') (h : K ≃ₜ K')
    (hLabels : ∀ i : J, ∀ p : K,
      (∃ hb : p ∈ M, markedBoundaryComponents Δ F hs hd z hz hf
        (ConnectedComponents.mk (⟨p,hb⟩ : M)) = i) ↔
      (∃ hb : h p ∈ M', markedBoundaryComponents Λ F' hs' hd' z' hz' hf'
        (ConnectedComponents.mk (⟨h p,hb⟩ : M')) = β i)) :
    ∃ H : OrbitSurface D ≃ₜ OrbitSurface D',
      (∀ p : K, H p.val.val = (h p).val.val) ∧
      (∀ i : J, H '' (S).ends i = (S').ends (β i)) ∧
      H '' imageDomain D C = imageDomain D' C' := by
  let : Finite (ConnectedComponents (boundary D C)) := finite_cut_boundary_components Δ F hs hd z hz
  let : Finite (ParabolicCuspClass D) := finite_finiteCutCuspClasses Δ F z hz hf
  let : Finite J := inferInstanceAs (Finite (ConnectedComponents (boundary D C) ⊕ ParabolicCuspClass D))
  let E := actualTargetCompactHomeomorph Δ F z hz
  let E' := actualTargetCompactHomeomorph Λ F' z' hz'
  let A := actualTargetCompactSet Δ F z hz
  let A' := actualTargetCompactSet Λ F' z' hz'
  let hC : A ≃ₜ A' := E.symm.trans (h.trans E')
  have hEnd (i : J) (p : A) : p.val ∈ (S).ends i ↔ (hC p).val ∈ ((S').reindex β).ends i := by
    let q := E.symm p
    have hEq : E q = p := E.apply_symm_apply p
    have hL := actualTargetClosedEnd_attach_label Δ F hs hd z hz hf i q
    have hR := actualTargetClosedEnd_attach_label Λ F' hs' hd' z' hz' hf' (β i) (h q)
    rw [show (E q).val = p.val from congrArg Subtype.val hEq] at hL
    exact hL.trans ((hLabels i q).trans hR.symm)
  obtain ⟨θ,H,hCore,hEnds⟩ := coreAndClosedCylinders_homeomorph_matching_attach S ((S').reindex β)
    (actualTargetCompactSet_isClosed Δ F z hz) (actualTargetCompactSet_isClosed Λ F' z' hz') hC hEnd
  have hE (i : J) : H '' (S).ends i = (S').ends (β i) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [hEnds i ⟨x,hx⟩]
      exact (((S).extendAngle ((S').reindex β) θ i) ⟨x,hx⟩).property
    · intro x hx
      obtain ⟨y,hy⟩ := ((S).extendAngle ((S').reindex β) θ i).surjective ⟨x,hx⟩
      exact ⟨y.val,y.property,(hEnds i y).trans (congrArg Subtype.val hy)⟩
  have hA : H '' A = A' := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [hCore ⟨x,hx⟩]
      exact (hC ⟨x,hx⟩).property
    · intro x hx
      obtain ⟨y,hy⟩ := hC.surjective ⟨x,hx⟩
      exact ⟨y.val,y.property,(hCore y).trans (congrArg Subtype.val hy)⟩
  have hU : H '' (⋃ i ∈ U, (S).ends i) = ⋃ i ∈ U', (S').ends i := by
    simp only [image_iUnion,hE]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨β i,hβ ▸ (mem_image_of_mem β hi),hx⟩
    · rintro ⟨i,hi,hx⟩
      obtain ⟨j,hj,rfl⟩ := hβ.symm ▸ hi
      exact ⟨j,hj,hx⟩
  refine ⟨H,fun p => ?_,hE,?_⟩
  · have hp := hCore (E p)
    change H p.val.val = _ at hp
    change H p.val.val = (E' (h (E.symm (E p)))).val at hp
    rwa [E.symm_apply_apply] at hp
  · rw [native_closed_chamber_eq_compact_and_cusps Δ F hs hd z hz,
      native_closed_chamber_eq_compact_and_cusps Λ F' hs' hd' z' hz',
      image_union,hA,hU]

end WP.V5.Local.MarkedReference
