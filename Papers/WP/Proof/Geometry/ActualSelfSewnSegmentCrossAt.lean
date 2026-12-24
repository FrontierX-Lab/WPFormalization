import Papers.WP.Proof.Geometry.ActualSelfSewnSegmentOppositeSides
import Papers.WP.Proof.Geometry.ActualSewnSegmentSignedLines
import Papers.WP.Proof.Geometry.ActualKleinAffineRayCoordinates
import Papers.WP.Proof.Local.ConformalWitness.RoseCrossing.OppositeRayCoordinates

/-! Genuine local topological transversality at the original self-sewn
cuff comes from the whole quotient traces on that same point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Local.ConformalWitness.IntersectionCandidate WP.V5.Local.ConformalWitness.RoseCrossing

/-- The sewn simple segment and its named original cuff really cross,
with the two whole traces carried onto the coordinate axes. -/
theorem actual_self_sewn_segment_crossAt_named_cuff
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : a 0 ∈ frontier (pieceDomain Δ F z))
    (hInt : ∀ t ∈ Ioo 0 ℓ, a t ∈ cutComponent Δ F z)
    (hDistinct : OrbitSurface.projection (pieceGroup Δ F z) (a 0) ≠
      OrbitSurface.projection (pieceGroup Δ F z) (a ℓ))
    (δ : Δ) (hδ : δ • a 0 = a ℓ)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ a) (Ico 0 ℓ))
    (c₀ : Classes.Primitive Δ) (hc₀ : c₀ ∈ F)
    (hc₀p : OrbitSurface.projection Δ (a 0) ∈ Classes.trace Δ c₀) :
    CrossAt (Classes.trace Δ c₀) ((OrbitSurface.projection Δ ∘ a) '' Icc 0 ℓ)
      (OrbitSurface.projection Δ (a 0)) := by
  obtain ⟨c, g, ε, hc, hε, _, hWall, hBegin, hEnd⟩ :=
    actual_self_sewn_segment_opposite_klein_sides Δ F hs hd z hz a ha.continuous ℓ hℓ h₀
      hInt hDistinct δ hδ
  let p := a 0
  let P := liftFrame Δ c g
  let b := centerOrientedAffine (boundaryAxisAffine P) (klein z)
  let A (t : ℝ) := δ⁻¹ • a t
  let π := OrbitSurface.projection Δ
  have hA : Isometry A := (OrbitSurface.isometry_action Δ δ⁻¹).comp ha
  have hInv : A ℓ = p := by change δ⁻¹ • a ℓ = a 0; rw [← hδ, inv_smul_smul]
  have hWallEq (w : ℍ) : b (klein w) = 0 ↔ w ∈ axisLift Δ c g := by
    rw [axisLift_eq_normalized]
    exact (centerOrientedAffine_zero _ _ _).trans (boundaryAxisAffine_zero_iff P w)
  have hp0 : b (klein p) = 0 := (hWallEq p).mpr hWall
  have hCuff : c = c₀ := by
    by_contra hne
    have hp : π p ∈ Classes.trace Δ c :=
      (projection_axisLift Δ c g) ▸ mem_image_of_mem π hWall
    exact Set.disjoint_left.mp (hd c hc c₀ hc₀ hne) hp hc₀p
  have hB : b.contLinear ≠ 0 := by
    intro h
    have hbz : b (klein z) < 0 :=
      component_oriented_strict Δ F z hz c hc g z (mem_cutComponent Δ F z hz)
    have hEq := b.contLinear_map_vsub (klein z) (klein p)
    rw [h, zero_apply, hp0, vsub_eq_sub, sub_zero] at hEq
    exact hbz.ne hEq.symm
  obtain ⟨E, hE, hCoord⟩ := exists_original_klein_coordinates_with_wall b p hp0 hB
  have hNeg : b (klein (a (ε/2))) < 0 := hBegin _ ⟨half_pos hε, half_lt_self hε⟩
  have hPos : 0 < b (klein (A (ℓ - ε/2))) :=
    hEnd _ ⟨by linarith only [hε], sub_lt_self _ (half_pos hε)⟩
  obtain ⟨m₀, hm₀⟩ := original_klein_transverse_line_is_graph p (a (ε/2)) E a ha
    (mem_range_self 0) (mem_range_self _) (by rw [hCoord]; exact hNeg.ne)
  obtain ⟨m₁, hm₁⟩ := original_klein_transverse_line_is_graph p (A (ℓ - ε/2)) E A hA
    ⟨ℓ,hInv⟩ (mem_range_self _) (by rw [hCoord]; exact hPos.ne')
  obtain ⟨U, hU, hU₀, hInj, hTrace⟩ :=
    OrbitSurface.exists_actual_sewn_segment_signed_line_trace Δ a ha ℓ hℓ δ hδ hSimple b hp0
      ε hε hBegin hEnd
  obtain ⟨r, hr, hWallLocal⟩ := cut_line_neighborhood Δ F hs hd
    (axisLift Δ c g) ⟨c,hc,g,rfl⟩ p hWall
  let V := U ∩ ball p r
  have hV : IsOpen V := hU.inter isOpen_ball
  let i (w : V) := π w.val
  let J (w : V) := E (klein w.val - klein p)
  let q : V := ⟨p, hU₀, mem_ball_self hr⟩
  have hEmbed : IsOpenEmbedding i := IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((OrbitSurface.continuous_projection Δ).comp continuous_subtype_val)
    (fun s t h => Subtype.ext (hInj s.property.1 t.property.1 h))
    ((OrbitSurface.isOpenQuotientMap_projection Δ).isOpenMap.comp
      hV.isOpenEmbedding_subtypeVal.isOpenMap)
  have hJ : IsOpenEmbedding J := hE.comp hV.isOpenEmbedding_subtypeVal
  have hJ0 : J q = (0, 0) := by change E (klein p - klein p) = _; rw [sub_self,map_zero]; rfl
  refine crossAt_of_opposite_linear_rays i hEmbed J hJ q hJ0
    (Classes.trace Δ c₀) ((π ∘ a) '' Icc 0 ℓ) m₀ m₁ ?_ ?_
  · intro w
    change π w.val ∈ Classes.trace Δ c₀ ↔ (E (klein w.val - klein p)).2 = 0
    rw [hCoord, hWallEq]
    constructor
    · intro h
      have hCut : w.val ∈ upstairsCut Δ F := ⟨c₀,hc₀,h⟩
      exact (hWallLocal.subset ⟨w.property.2,hCut⟩).2
    · intro h
      rw [← hCuff, ← projection_axisLift Δ c g]
      exact mem_image_of_mem π h
  · intro w
    change π w.val ∈ (π ∘ a) '' Icc 0 ℓ ↔ _
    rw [hTrace _ w.property.1, hm₀, hm₁, ← hCoord]
    exact or_congr and_comm and_comm

end WP.Geometry.HyperbolicModel.FiniteCut
