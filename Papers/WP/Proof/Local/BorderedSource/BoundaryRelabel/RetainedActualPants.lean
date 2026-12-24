import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered
import Papers.WP.Proof.Topology.Classical.RetainedStandardPantsChart

/-! The interior of an actual cut pair of pants, together with any one
of its original physical cuffs, is a twice-punctured closed disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.Topology.StandardOrientable
open WP.V5.Spectral.NativePantsBoundaryProof WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush
open WP.Geometry.HyperbolicCusps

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
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "Ke" => finiteCutCompactCore Δ F z hz

/-- The genuine open interior together with only the specified actual
physical component of the original cut piece. -/
def actualRetainedPantsSet (v : ConnectedComponents S) : Set (Space Γ C) :=
  {p | ∀ h : p ∈ S, ConnectedComponents.mk (⟨p,h⟩ : S) = v}

/-- The chart retains the literal specified cuff and sends precisely that
actual physical boundary to the unit circle of the twice-punctured disk. -/
theorem actual_retained_cut_pants_disk
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3)
    (v : ConnectedComponents S) :
    ∃ e : actualRetainedPantsSet Δ F z v ≃ₜ TwicePuncturedDisk,
      ∀ p, p.val ∈ S ↔ ‖(e p).val‖ = 1 := by
  obtain ⟨_,m,U,hFree,_,hm,_⟩ := borderedGeometry_genus_semantics Δ F z hz hf hs hd
  have hM : m = 3 := by
    change Nat.card (ParabolicCuspClass Γ) + Nat.card (ConnectedComponents S) = 3 at hB
    exact hm.trans ((Nat.add_comm _ _).trans hB)
  have hStock : Nonempty (PairModel Ke (markedCoreBoundary Δ F hs hd z hz hf) 0 3) := by
    rw [← hFree,← hM,← hG]
    exact ⟨U⟩
  obtain ⟨U⟩ := hStock
  obtain ⟨P,hFix,SB,hSB,L,hLabel,hZ,hZLabel,E,hE,hBoundary⟩ :=
    pair_cusp_deletion Δ F z hz hf hs hd _ U rfl
  have hPhysicalLabel (p : S) :
      L (ConnectedComponents.mk (⟨(E p.val).val,(hBoundary p.val).mp p.property⟩ :
        StandardPantsBoundary)) = Sum.inl (ConnectedComponents.mk p) := by
    obtain ⟨⟨k,t⟩,ht⟩ := (physicalCircleSum Δ F hs hd z hz).surjective p
    have hRead := physicalCircleSumMap_component Δ F hs hd z hz ⟨k,t⟩
    rw [← physicalCircleSum_forward,ht] at hRead
    have hCircle : (E p.val).val = (SB ⟨.inl k,t⟩).val := by
      rw [hE,hSB]
      apply congrArg U.homeomorph
      apply Subtype.ext
      change (P p.val).val.val = (physicalCircleSumMap Δ F hs hd z hz ⟨k,t⟩).val
      rw [hFix p.val p.property,← physicalCircleSum_forward,ht]
    rw [show (⟨(E p.val).val,(hBoundary p.val).mp p.property⟩ : StandardPantsBoundary) =
      SB ⟨.inl k,t⟩ from Subtype.ext hCircle,hLabel,hRead]
  let k := L.symm (Sum.inl v)
  let Z := U.homeomorph '' neckSet Δ F z hz hf hs hd
  let W := retainedPantsSet k
  have hZB : Z ⊆ StandardPantsBoundary := by
    intro x hx
    change x ∈ U.homeomorph '' neckSet Δ F z hz hf hs hd at hx
    rw [hZ] at hx
    obtain ⟨c,t,rfl⟩ := mem_iUnion.mp hx
    exact (SB ⟨.inr c,t⟩).property
  have hW : W ⊆ Zᶜ := by
    intro x hx hZx
    have h := hx (hZB hZx)
    obtain ⟨c,hc⟩ := (hZLabel ⟨x,hZB hZx⟩).mp hZx
    have hv : L k = Sum.inl v := L.apply_symm_apply _
    rw [h,hv] at hc
    cases hc
  let T : Set (Zᶜ : Set StandardPants) := Subtype.val ⁻¹' W
  have hRetain (p : Space Γ C) : p ∈ actualRetainedPantsSet Δ F z v ↔ E p ∈ T := by
    constructor
    · intro hp hEbd
      let hpbd := (hBoundary p).mpr hEbd
      have h := hPhysicalLabel ⟨p,hpbd⟩
      apply L.injective
      exact h.trans (congrArg Sum.inl (hp hpbd)) |>.trans (L.apply_symm_apply _).symm
    · intro h hp
      have hEbd := (hBoundary p).mp hp
      have hEq := h hEbd
      have hL := hPhysicalLabel ⟨p,hp⟩
      rw [hEq,L.apply_symm_apply] at hL
      exact (Sum.inl.inj hL).symm
  let H : T ≃ₜ W :=
    { toFun := fun p => ⟨p.val.val,p.property⟩
      invFun := fun p => ⟨⟨p.val,hW p.property⟩,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  obtain ⟨J,hJ⟩ := WP.Topology.Classical.retained_standard_pants_boundary_chart k
  let e := (E.subtype hRetain).trans (H.trans J)
  refine ⟨e,fun p => ?_⟩
  exact (hBoundary p.val).trans (hJ (H ((E.subtype hRetain) p)))

#print axioms actual_retained_cut_pants_disk

end WP.V5.BoundaryRelabelProposal
