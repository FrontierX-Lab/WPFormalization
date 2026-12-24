import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RetainedActualPants
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.StockRetainedPantsEndCoordinates
import Papers.WP.Proof.Topology.ActualMarkedCoreCanonicalCircles

/-! The two punctures of an actual retained cut pair of pants are the
actual remaining marked compact-core circles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open WP.Topology.RetainedPantsChart WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.PushIn
open LeanEval.Topology.ClassificationOfSurfaces

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "S" => ConvexDomain.boundary Γ C
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "M" => markedIndex Δ F z
local notation "m" => markedCircleMap Δ F hs hd z hz hf
local notation "neck" => neckSet Δ F z hz hf hs hd

/-- The two points of the retained disk correspond to exactly two original
marked ends of its actual compact core. This identifies the full fibers,
including when either original end is a physical circle or a cusp neck. -/
theorem actual_retained_cut_pants_end_coordinates_with_cusp_rays
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3)
    (v : ConnectedComponents S) :
    ∃ (L : Fin 3 ≃ M) (j : Fin 3)
      (J : actualRetainedPantsSet Δ F z v ≃ₜ TwicePuncturedDisk)
      (f : C(Ke, ℂ)) (P : Space Γ C ≃ₜ ↥(neckᶜ)),
      L j = Sum.inl v ∧
      (∀ p ∈ S, (P p).val.val = p) ∧
      (∀ p, (J p).val = f (P p.val).val) ∧
      (∀ p, p.val ∈ S ↔ ‖(J p).val‖ = 1) ∧
      (∀ p, f p = (1/2 : ℂ) ↔ p ∈ range (fun u => m ⟨L (nextBoundary j),u⟩)) ∧
      (∀ p, f p = -(1/2 : ℂ) ↔ p ∈ range (fun u => m ⟨L (lastBoundary j),u⟩)) ∧
      ∀ c, ∀ r : AddCircle (cuspClassShift Γ c) ×
          Ici (cuspCutHeight (cuspClassShift Γ c) (outerDepth Δ F z hz)),
        (P (outerTailPoint Δ F z hz c r)).val.val.val =
          actualCylinderInclusion Γ (cuspClassPrimitive Γ c).val
            (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
            (r.1, heightCompress
              (cuspCutHeight (cuspClassShift Γ c) (outerDepth Δ F z hz))
              (cuspCutHeight (cuspClassShift Γ c) (finiteCutCoreDepth Δ F z hz)) r.2.val) := by
  have hvalid : 1 ≤ 0 ∨ 1 ≤ 3 := Or.inr (by decide)
  obtain ⟨_,n,U,hFree,_,hm,_⟩ := borderedGeometry_genus_semantics Δ F z hz hf hs hd
  have hN : n = 3 := by
    change Nat.card (ParabolicCuspClass Γ) + Nat.card (ConnectedComponents S) = 3 at hB
    exact hm.trans ((Nat.add_comm _ _).trans hB)
  have hStock : Nonempty (PairModel Ke (markedCoreBoundary Δ F hs hd z hz hf) 0 3) := by
    rw [← hFree,← hN,← hG]
    exact ⟨U⟩
  obtain ⟨U⟩ := hStock
  obtain ⟨L,A,hA⟩ := actual_marked_circles_transport_along_pair Δ F hs hd z hz hf U hvalid
  obtain ⟨_,_,_,P,_,hFix,hTail⟩ := exists_original_neck_push Δ F z hz hf hs hd
  let U₀ := U.homeomorph.trans (orientableModelHomeomorph 0 3 hvalid)
  let j := L.symm (Sum.inl v)
  have hJ : L j = Sum.inl v := L.apply_symm_apply _
  have hCore (p : Ke) (k : Fin 3) :
      U₀ p ∈ freeCircleSet 0 3 k ↔ p ∈ range (fun u => m ⟨L k,u⟩) := by
    constructor
    · intro hp
      obtain ⟨u,hu⟩ := (freeCircleHomeomorph 0 3 hvalid k).surjective ⟨U₀ p,hp⟩
      exact ⟨A k u,U₀.injective ((hA k u).trans (congrArg Subtype.val hu))⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨t,rfl⟩ := (A k).surjective u
      change orientableModelHomeomorph 0 3 hvalid (U.homeomorph (m ⟨L k,A k t⟩)) ∈ _
      rw [hA]
      exact (freeCircleHomeomorph 0 3 hvalid k t).property
  have hPull (p : Space Γ C) (i : M) :
      (P p).val ∈ range (fun u => m ⟨i,u⟩) ↔
        ∃ hp : p ∈ S, i = Sum.inl (ConnectedComponents.mk (⟨p,hp⟩ : S)) := by
    constructor
    · rintro ⟨u,hu⟩
      cases i with
      | inl k =>
        let b := physicalCircleSumMap Δ F hs hd z hz ⟨k,u⟩
        have he : (P b.val).val = (P p).val := by
          apply Subtype.ext
          exact (hFix b.val b.property).trans (congrArg Subtype.val hu)
        have hp : b.val = p := P.injective (Subtype.ext he)
        have hB' : p ∈ S := hp ▸ b.property
        have hEq : b = (⟨p,hB'⟩ : S) := Subtype.ext hp
        refine ⟨hB',congrArg Sum.inl ?_⟩
        rw [← hEq]
        exact (physicalCircleSumMap_component Δ F hs hd z hz ⟨k,u⟩).symm
      | inr c =>
        exact False.elim ((P p).property (mem_iUnion.mpr ⟨c,⟨u,hu⟩⟩))
    · rintro ⟨hp,rfl⟩
      obtain ⟨⟨k,u⟩,hu⟩ := (physicalCircleSum Δ F hs hd z hz).surjective ⟨p,hp⟩
      have hk : ConnectedComponents.mk (⟨p,hp⟩ : S) = k := by
        rw [← hu,physicalCircleSum_forward,physicalCircleSumMap_component]
      rw [hk]
      refine ⟨u,Subtype.ext ?_⟩
      change (physicalCircleSumMap Δ F hs hd z hz ⟨k,u⟩).val = (P p).val.val
      rw [hFix p hp,← physicalCircleSum_forward,hu]
  have hCircle (p : Space Γ C) (k : Fin 3) :
      U₀ (P p).val ∈ freeCircleSet 0 3 k ↔
        ∃ hp : p ∈ S, L k = Sum.inl (ConnectedComponents.mk (⟨p,hp⟩ : S)) :=
    (hCore (P p).val k).trans (hPull p (L k))
  let W : Set StockPants := (removedFreeCircles j)ᶜ
  let Z : Set StockPants := U₀ '' neck
  have hW : W ⊆ Zᶜ := by
    rintro x hx ⟨p,hp,rfl⟩
    obtain ⟨c,u,rfl⟩ := mem_iUnion.mp hp
    let k := L.symm (Sum.inr c)
    have hK : L k = Sum.inr c := L.apply_symm_apply _
    have hne : k ≠ j := by
      intro he
      rw [he,hJ] at hK
      cases hK
    have hF : U₀ (coreNeck Δ F hs hd z hz hf c u) ∈ freeCircleSet 0 3 k := by
      apply (hCore _ k).mpr
      rw [hK]
      exact mem_range_self _
    rcases (ne_iff_otherBoundary j k).mp hne with hk | hk
    · exact hx (Or.inl (hk ▸ hF))
    · exact hx (Or.inr (hk ▸ hF))
  let U₁ : ↥(neckᶜ) ≃ₜ ↥(Zᶜ) :=
    U₀.subtype (fun _ => (not_congr U₀.injective.mem_set_image).symm)
  let P₁ := P.trans U₁
  let T : Set (Zᶜ : Set StockPants) := Subtype.val ⁻¹' W
  have hRetain (p : Space Γ C) : p ∈ actualRetainedPantsSet Δ F z v ↔ P₁ p ∈ T := by
    change (∀ hp : p ∈ S, ConnectedComponents.mk (⟨p,hp⟩ : S) = v) ↔
      U₀ (P p).val ∉ removedFreeCircles j
    constructor
    · intro hp hMem
      rcases hMem with hMem | hMem
      · obtain ⟨b,hb⟩ := (hCircle p (nextBoundary j)).mp hMem
        have he : nextBoundary j = j := L.injective (hb.trans ((congrArg Sum.inl (hp b)).trans hJ.symm))
        exact nextBoundary_ne j he
      · obtain ⟨b,hb⟩ := (hCircle p (lastBoundary j)).mp hMem
        have he : lastBoundary j = j := L.injective (hb.trans ((congrArg Sum.inl (hp b)).trans hJ.symm))
        exact lastBoundary_ne j he
    · intro hMem hp
      let k := L.symm (Sum.inl (ConnectedComponents.mk (⟨p,hp⟩ : S)))
      have hK : L k = _ := L.apply_symm_apply _
      have hk : k = j := by
        by_contra hNe
        have hF := (hCircle p k).mpr ⟨hp,hK⟩
        rcases (ne_iff_otherBoundary j k).mp hNe with hk | hk
        · exact hMem (Or.inl (hk ▸ hF))
        · exact hMem (Or.inr (hk ▸ hF))
      rw [hk,hJ] at hK
      exact (Sum.inl.inj hK).symm
  let H : T ≃ₜ W :=
    { toFun := fun p => ⟨p.val.val,p.property⟩
      invFun := fun p => ⟨⟨p.val,hW p.property⟩,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  obtain ⟨J,f,hEq,hBd,hNext,hLast⟩ := stock_retained_pants_end_coordinates j
  refine ⟨L,j,((P₁.subtype hRetain).trans H).trans J,f.comp
    ⟨U₀,U₀.continuous⟩,P,hJ,hFix,fun p => hEq _,fun p => ?_,
      fun p => (hNext (U₀ p)).trans (hCore p _),fun p => (hLast (U₀ p)).trans (hCore p _),hTail⟩
  have hb : p.val ∈ S ↔ U₀ (P p.val).val ∈ freeSideSet 0 3 := by
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨j,(hCircle p.val j).mpr ⟨hp,hJ.trans
        (congrArg Sum.inl (p.property hp)).symm⟩⟩
    · intro hp
      obtain ⟨k,hk⟩ := mem_iUnion.mp hp
      exact ((hCircle p.val k).mp hk).choose
  exact hb.trans (hBd (H ((P₁.subtype hRetain) p)))

/-- The two points of the retained disk correspond to exactly two original
marked ends of its actual compact core. This identifies the full fibers,
including when either original end is a physical circle or a cusp neck. -/
theorem actual_retained_cut_pants_end_coordinates
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3)
    (v : ConnectedComponents S) :
    ∃ (L : Fin 3 ≃ M) (j : Fin 3)
      (J : actualRetainedPantsSet Δ F z v ≃ₜ TwicePuncturedDisk)
      (f : C(Ke, ℂ)) (P : Space Γ C ≃ₜ ↥(neckᶜ)),
      L j = Sum.inl v ∧
      (∀ p ∈ S, (P p).val.val = p) ∧
      (∀ p, (J p).val = f (P p.val).val) ∧
      (∀ p, p.val ∈ S ↔ ‖(J p).val‖ = 1) ∧
      (∀ p, f p = (1/2 : ℂ) ↔ p ∈ range (fun u => m ⟨L (nextBoundary j),u⟩)) ∧
      (∀ p, f p = -(1/2 : ℂ) ↔ p ∈ range (fun u => m ⟨L (lastBoundary j),u⟩)) := by
  obtain ⟨L,j,J,f,P,hJ,hFix,hRead,hBoundary,hPlus,hMinus,_⟩ :=
    actual_retained_cut_pants_end_coordinates_with_cusp_rays Δ F z hz hf hs hd hG hB v
  exact ⟨L,j,J,f,P,hJ,hFix,hRead,hBoundary,hPlus,hMinus⟩

#print axioms actual_retained_cut_pants_end_coordinates_with_cusp_rays
#print axioms actual_retained_cut_pants_end_coordinates

end WP.V5.BoundaryRelabelProposal
