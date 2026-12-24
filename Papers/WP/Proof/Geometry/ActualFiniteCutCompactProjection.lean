import Papers.WP.Proof.Geometry.ActualFiniteCutLocalChambers
import Papers.WP.Proof.Geometry.DirichletCompactLift

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2, ℝ))
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- The actual translated open component, indexed by its real set, not its deck label. -/
def translatedCutComponent (γ : Δ) : ActualCutComponent Δ F :=
  ⟨(fun x : ℍ => γ • x) '' cutComponent Δ F z,
    γ • z, (cutOpen_invariant Δ F γ z).mpr hz, image_cutComponent Δ F γ z hz⟩

/-- Its real closure is the same translated C_U. -/
lemma translatedCutComponent_closure (γ : Δ) :
    closure (translatedCutComponent Δ F z hz γ).val =
      (fun x : ℍ => γ • x) '' pieceDomain Δ F z := by
  change closure ((fun x : ℍ => γ • x) '' cutComponent Δ F z) = _
  exact (Homeomorph.smul (γ : SL(2, ℝ))).image_closure (cutComponent Δ F z) |>.symm

include hz in
/-- Equality of actual translated components makes their specified transporter
an element of the genuine original component stabilizer. -/
lemma equal_translated_component_transporter (γ δ : Δ)
    (he : (fun x : ℍ => γ • x) '' cutComponent Δ F z =
      (fun x : ℍ => δ • x) '' cutComponent Δ F z) :
    ((δ : SL(2, ℝ))⁻¹ * (γ : SL(2, ℝ))) ∈ pieceGroup Δ F z := by
  have hzU := mem_cutComponent Δ F z hz
  obtain ⟨u, hu, heq⟩ := he.subset ⟨z, hzU, rfl⟩
  change δ • u = γ • z at heq
  have hpt : (δ⁻¹ * γ) • z = u := by rw [mul_smul, ← heq, inv_smul_smul]
  have hm := mem_pieceStabilizer_of_point Δ F z (δ⁻¹ * γ) z hzU (hpt.symm ▸ hu)
  exact Subgroup.mem_map.mpr ⟨δ⁻¹ * γ, hm, rfl⟩

variable [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
include hz hs hd

/-- The entire inverse image over a compact ambient set has a finite true compact
lift cover. This does not assert that the whole subgroup orbit has finite area. -/
theorem piece_ambient_compact_lift_cover (K : Set (OrbitSurface Δ)) (hK : IsCompact K) :
    ∃ (T : Type) (_ : Finite T) (a : T → Δ) (L : Set ℍ), IsCompact L ∧
      imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z) ∩ ambientMap Δ F z ⁻¹' K =
        ⋃ i : T, OrbitSurface.projection (pieceGroup Δ F z) ''
          (pieceDomain Δ F z ∩ (fun x : ℍ => (a i : SL(2, ℝ))⁻¹ • x) '' L) := by
  classical
  let Γ := pieceGroup Δ F z
  let L := dirichletLift Δ UpperHalfPlane.I K
  have hL : IsCompact L := isCompact_dirichletLift Δ UpperHalfPlane.I K hK
  have hπL : OrbitSurface.projection Δ '' L = K :=
    projection_image_dirichletLift Δ UpperHalfPlane.I K
  let S : Set (ActualCutComponent Δ F) := {D | (closure D.val ∩ L).Nonempty ∧
    ∃ γ : Δ, translatedCutComponent Δ F z hz γ = D}
  have hS : S.Finite := (finite_closedCutComponents_meeting_compact Δ F hs hd L hL).subset
    (fun _ h => h.1)
  let : Finite S := hS.to_subtype
  choose a ha using (fun i : S => i.property.2)
  refine ⟨S, inferInstance, a, L, hL, ?_⟩
  ext p
  constructor
  · rintro ⟨⟨x, hxC, hxp⟩, hpK⟩
    have hxK : OrbitSurface.projection Δ x ∈ K := by
      rw [← ambientMap_project Δ F z x, hxp]
      exact hpK
    obtain ⟨y, hyL, hyx⟩ := hπL.symm.subset hxK
    obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Δ x y).mp hyx.symm
    let D := translatedCutComponent Δ F z hz δ
    have hyD : y ∈ closure D.val := by
      rw [translatedCutComponent_closure]
      exact ⟨x, hxC, hδ⟩
    let i : S := ⟨D, ⟨⟨y, hyD, hyL⟩, δ, rfl⟩⟩
    have hsets : (fun w : ℍ => δ • w) '' cutComponent Δ F z =
        (fun w : ℍ => a i • w) '' cutComponent Δ F z :=
      (congrArg Subtype.val (ha i)).symm
    have hm := equal_translated_component_transporter Δ F z hz δ (a i) hsets
    let η : Γ := ⟨(a i : SL(2, ℝ))⁻¹ * (δ : SL(2, ℝ)), hm⟩
    have hyη : (a i : SL(2, ℝ))⁻¹ • y = (η : SL(2, ℝ)) • x := by
      change _ = ((a i : SL(2, ℝ))⁻¹ * (δ : SL(2, ℝ))) • x
      rw [mul_smul]
      change _ = (a i : SL(2, ℝ))⁻¹ • (δ • x)
      rw [hδ]
    refine mem_iUnion.mpr ⟨i, (a i : SL(2, ℝ))⁻¹ • y, ⟨?_, ⟨y, hyL, rfl⟩⟩, ?_⟩
    · rw [hyη]
      exact pieceDomain_invariant Δ F z η x hxC
    · rw [hyη]
      have hpη := OrbitSurface.projection_smul Γ η x
      exact hpη.trans hxp
  · intro hp
    obtain ⟨i, x, ⟨hxC, y, hyL, rfl⟩, hxp⟩ := mem_iUnion.mp hp
    refine ⟨⟨_, hxC, hxp⟩, ?_⟩
    change ambientMap Δ F z p ∈ K
    rw [← hxp, ambientMap_project]
    have hyK := hπL.subset ⟨y, hyL, rfl⟩
    simpa only [show (a i : SL(2, ℝ))⁻¹ • y = (a i)⁻¹ • y from rfl,
      OrbitSurface.projection_smul] using hyK

/-- Genuine compactness of every entire intrinsic inverse image in the ambient orbit carrier. -/
theorem isCompact_piece_ambient_inverse_image (K : Set (OrbitSurface Δ)) (hK : IsCompact K) :
    IsCompact (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z) ∩
      ambientMap Δ F z ⁻¹' K) := by
  obtain ⟨T, hT, a, L, hL, he⟩ := piece_ambient_compact_lift_cover Δ F z hz hs hd K hK
  have : Finite T := hT
  rw [he]
  apply isCompact_iUnion
  intro i
  exact ((hL.image (continuous_const_smul (a i : SL(2, ℝ))⁻¹)).inter_left
    (pieceDomain_closed Δ F z)).image (OrbitSurface.continuous_projection (pieceGroup Δ F z))

/-- The actual same closed-piece map is proper on compact sets, preserving both
intrinsic physical sides instead of taking ordinary closure in the ambient quotient. -/
theorem closedPieceAmbientMap_compact_preimage (K : Set (OrbitSurface Δ)) (hK : IsCompact K) :
    IsCompact (closedPieceAmbientMap Δ F z ⁻¹' K) := by
  apply (IsEmbedding.subtypeVal.isCompact_iff).mpr
  have he : Subtype.val '' (closedPieceAmbientMap Δ F z ⁻¹' K) =
      imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z) ∩ ambientMap Δ F z ⁻¹' K := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
    · rintro ⟨hp, hpk⟩
      exact ⟨⟨p, hp⟩, hpk, rfl⟩
  rw [he]
  exact isCompact_piece_ambient_inverse_image Δ F z hz hs hd K hK

end WP.Geometry.HyperbolicModel.FiniteCut
