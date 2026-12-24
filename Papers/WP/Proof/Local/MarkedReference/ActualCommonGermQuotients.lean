import Papers.WP.Proof.Local.MarkedReference.ActualMatchedClosedEnds
import Papers.WP.Proof.Topology.StandardOrientableReflection
import Papers.WP.Proof.Topology.StandardModelHalfAtlas
import Papers.WP.Proof.Topology.RelativeHomeomorphGerm
import Papers.WP.Proof.Topology.ClosedCylinderEndNeighborhoods
import Papers.WP.Proof.Geometry.HyperbolicSmooth

/-! Choose the oriented compact-pair extension by reflecting the literal
polygon if necessary. Normalize the resulting quotient map on one
common original upstairs chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Topology
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open PrimitiveAxisBridge FiniteCut PhysicalCuspLabels StandardOrientable
open CanonicalOrientableBoundary
open LeanEval.Topology.ClassificationOfSurfaces
open RelativeHomeomorphGerm PlanarDiskCollarGerm
open scoped ComplexConjugate

variable (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

theorem actual_original_common_projection_chart
    (D : Subgroup SL(2,ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ] (x : ℍ) :
    ∃ E : OpenPartialHomeomorph (OrbitSurface G) (OrbitSurface D),
      OrbitSurface.projection G x ∈ E.source ∧
      (∀ᶠ w in 𝓝 x, E (OrbitSurface.projection G w) = OrbitSurface.projection D w) := by
  let π := OrbitSurface.projection G
  let ρ := OrbitSurface.projection D
  obtain ⟨U,hu,hxu,hπ⟩ :=
    (OrbitSurface.projection_isCoveringMap G).isLocalHomeomorph.isLocallyInjective x
  obtain ⟨V,hv,hxv,hρ⟩ :=
    (OrbitSurface.projection_isCoveringMap D).isLocalHomeomorph.isLocallyInjective x
  let W := U ∩ V
  have hW : IsOpen W := hu.inter hv
  let E₀ := OpenPartialHomeomorph.ofContinuousOpen ((hπ.mono inter_subset_left).toPartialEquiv π W)
    (OrbitSurface.continuous_projection G).continuousOn
    (OrbitSurface.isOpenQuotientMap_projection G).isOpenMap hW
  let E₁ := OpenPartialHomeomorph.ofContinuousOpen ((hρ.mono inter_subset_right).toPartialEquiv ρ W)
    (OrbitSurface.continuous_projection D).continuousOn
    (OrbitSurface.isOpenQuotientMap_projection D).isOpenMap hW
  let E := E₀.symm.trans E₁
  have hAll (y : ℍ) (hy : y ∈ W) : π y ∈ E.source ∧ E (π y) = ρ y := by
    have h := E₀.left_inv (show y ∈ E₀.source from hy)
    have hEq : E₀.symm (π y) = y := h
    have hy' : E₀.symm (π y) ∈ E₁.source := by rw [hEq]; exact hy
    refine ⟨⟨E₀.map_source hy,hy'⟩,?_⟩
    change ρ (E₀.symm (π y)) = ρ y
    rw [hEq]
  refine ⟨E,(hAll x ⟨hxu,hxv⟩).1,?_⟩
  exact Filter.mem_of_superset (hW.mem_nhds ⟨hxu,hxv⟩) (fun y hy => (hAll y hy).2)

variable {d : ℝ} {g n : ℕ}
variable (P : PairModel (deepParabolicTruncation G d) (coreBoundary G d) g n)
variable (hv : 1 ≤ g ∨ 1 ≤ n)

def referenceStockPoint (z : ball (0 : ℂ) 1) : deepParabolicTruncation G d :=
  P.homeomorph.symm ((orientableModelHomeomorph g n hv).symm (stockInteriorProjection g n z))

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
private theorem referenceStockPoint_not_boundary (z : ball (0 : ℂ) 1) :
    referenceStockPoint G P hv z ∉ coreBoundary G d := by
  rw [P.mem_boundary_iff,referenceStockPoint,P.homeomorph.apply_symm_apply,
    orientableModel_boundary g n hv,(orientableModelHomeomorph g n hv).apply_symm_apply]
  exact stockInteriorProjection_not_mem_freeSideSet g n hv z

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
private theorem referenceStockPoint_isOpenEmbedding :
    IsOpenEmbedding (fun z : ball (0 : ℂ) 1 => (referenceStockPoint G P hv z).val) := by
  let a := (orientableModelHomeomorph g n hv).symm.trans P.homeomorph.symm
  let f (z : ball (0 : ℂ) 1) := a (stockInteriorProjection g n z)
  have hf : IsOpenEmbedding f := a.isOpenEmbedding.comp (stockInteriorProjection_isOpenEmbedding g n hv)
  let u (z : ball (0 : ℂ) 1) : ↥((coreBoundary G d)ᶜ) :=
    ⟨f z,referenceStockPoint_not_boundary G P hv z⟩
  have hu : IsOpenEmbedding u := IsOpenEmbedding.of_comp u
    (show IsOpenEmbedding (Subtype.val : ↥((coreBoundary G d)ᶜ) → _) from
      (isOpen_iff_mem_nhds.mpr (by
        intro x hx
        change x.val ∉ frontier (deepParabolicTruncation G d) at hx
        exact (isClosed_frontier.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx
      )).isOpenEmbedding_subtypeVal) hf
  let e := (coreInteriorComplementHomeomorph G d).symm
  exact isOpen_interior.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp hu)

theorem polygonReflection_matches_phase (z : ℂ) :
    polygonPlaneReflection g n z = reflectedAtPhase (seamTurn g n) z := by
  rw [polygonPlaneReflection_apply]
  change (Real.fourierChar (seamTurn g n) : ℂ) * conj z =
    (AddCircle.toCircle ((seamTurn g n : ℝ) : UnitAddCircle) : ℂ) * conj z
  rw [AddCircle.toCircle_apply_mk,Real.fourierChar_apply',div_one]

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem referenceStockChart :
    ∃ p : OpenPartialHomeomorph ℂ (OrbitSurface G),
      p.source = ball 0 1 ∧ ∀ z : ball (0 : ℂ) 1, p z.val = (referenceStockPoint G P hv z).val := by
  let _ : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩
  let c := isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : ball (0 : ℂ) 1 → ℂ)
  let f := fun z : ball (0 : ℂ) 1 => (referenceStockPoint G P hv z).val
  let w := (referenceStockPoint_isOpenEmbedding G P hv).toOpenPartialHomeomorph f
  have hc : c.target = ball (0 : ℂ) 1 := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    ext z
    exact ⟨fun ⟨w,hw⟩ => hw ▸ w.property,fun hz => ⟨⟨z,hz⟩,rfl⟩⟩
  refine ⟨c.symm.trans w,?_,?_⟩
  · change c.target ∩ c.symm ⁻¹' univ = _
    rw [preimage_univ,inter_univ,hc]
  · intro z
    have he : c.symm z.val = z := IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
    change w (c.symm z.val) = f z
    rw [he,IsOpenEmbedding.toOpenPartialHomeomorph_apply]

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hG : OrbitSurface.area G univ ≠ ⊤) (hd0 : 0 < d) (hd1 : d < 1/4)

local notation "D" => pieceGroup Δ F z
local notation "J" => markedIndex Δ F z
local notation "S" => actualClosedCuspCylinders G d hd0 hd1
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd z hz

include hG hv P in
/-- The genuine complete quotient comparison can be made identical on
one original common covering chart, while retaining the actual deep
end matching. -/
theorem actual_matching_quotients_with_common_germ
    (Q : PairModel (finiteCutCompactCore Δ F z hz) (markedCoreBoundary Δ F hs hd z hz hf) g n) :
    ∃ (ε : ParabolicCuspClass G ≃ J) (h : OrbitSurface G ≃ₜ OrbitSurface D) (x : ℍ),
      (∀ᶠ y in 𝓝 x, OrbitSurface.projection D y = h (OrbitSurface.projection G y)) ∧
      ∀ c, ∃ t : ℝ, ∀ p : (S).ends c, t ≤ (((S).chart c) p).1.val →
        h p.val ∈ actualTargetClosedEndSets Δ F hs hd z hz (ε c) := by
  let reflection := polygonModelReflection g n hv
  let P' : PairModel (deepParabolicTruncation G d) (coreBoundary G d) g n :=
    ⟨P.homeomorph.trans reflection,fun x => (P.mem_boundary_iff x).trans
      (polygonModelReflection_boundary g n hv (P.homeomorph x))⟩
  obtain ⟨ε₀,θ₀,H₀,h₀,hEnd₀⟩ :=
    actual_matching_core_pairs_extend Δ F hs hd z hz hf G hG d hd0 hd1 P Q
  obtain ⟨ε₁,θ₁,H₁,h₁,hEnd₁⟩ :=
    actual_matching_core_pairs_extend Δ F hs hd z hz hf G hG d hd0 hd1 P' Q
  obtain ⟨p,hp,hP⟩ := referenceStockChart G P hv
  obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective G (p 0)
  obtain ⟨E,hSource,hE⟩ := actual_original_common_projection_chart G D x
  have h0P : 0 ∈ p.source := hp.symm ▸ mem_ball_self zero_lt_one
  have hESource : p 0 ∈ E.source := hx ▸ hSource
  let y := E (p 0)
  let a := seamTurn g n
  let u₀ : Fin 1 → OrbitSurface D := fun _ => H₀ (p 0)
  let u₁ : Fin 1 → OrbitSurface D := fun _ => y
  have hU₀ : Injective u₀ := fun _ _ _ => Subsingleton.elim _ _
  have hU₁ : Injective u₁ := fun _ _ _ => Subsingleton.elim _ _
  let : ConnectedSpace ℍ := horizontalCoordinates.symm.surjective.connectedSpace
    horizontalCoordinates.symm.continuous
  let : ConnectedSpace (OrbitSurface D) :=
    (OrbitSurface.projection_surjective D).connectedSpace (OrbitSurface.continuous_projection D)
  obtain ⟨V,K,hK,_,hV,hMove⟩ := SurfaceMarkedPointMotion.exists_homeomorph_matching_marks
    (univ : Set (OrbitSurface D)) isOpen_univ isPreconnected_univ ∅ finite_empty u₀ u₁
    hU₀ hU₁ (fun _ => by simp) (fun _ => by simp)
  let H₀' := H₀.trans V
  let H₁' := H₁.trans V
  have hCenter : H₀' (p 0) = E (p 0) := hMove 0
  let e₀ := chartAt ℂ y
  let e := e₀.trans ((Homeomorph.subRight (e₀ y)).toOpenPartialHomeomorph)
  have he₀ : y ∈ e.source := ⟨mem_chart_source ℂ y,mem_univ _⟩
  have heCenter : e y = 0 := sub_self _
  have hReflect : ∀ᶠ w in 𝓝 (0 : ℂ), H₁' (p w) = H₀' (p (reflectedAtPhase a w)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : 0 < (1 : ℝ)))] with w hw
    have hw' : reflectedAtPhase a w ∈ ball 0 1 := by
      rw [mem_ball_zero_iff,reflectedAtPhase_norm]
      exact mem_ball_zero_iff.mp hw
    let w₀ : ball (0 : ℂ) 1 := ⟨w,hw⟩
    let w₁ : ball (0 : ℂ) 1 := ⟨reflectedAtPhase a w,hw'⟩
    change V (H₁ (p w₀.val)) = V (H₀ (p w₁.val))
    rw [hP w₀,hP w₁,h₁,h₀]
    apply congrArg (fun t => V ((actualTargetCompactHomeomorph Δ F z hz (Q.homeomorph.symm t)).val))
    change reflection (P.homeomorph (referenceStockPoint G P hv w₀)) =
      P.homeomorph (referenceStockPoint G P hv w₁)
    rw [referenceStockPoint,referenceStockPoint,P.homeomorph.apply_symm_apply,P.homeomorph.apply_symm_apply]
    rw [show stockInteriorProjection g n w₀ =
      Quot.mk (OrientableRel g n) ⟨w₀.val,ball_subset_closedBall hw⟩ from rfl]
    rw [polygonModelReflection_representative]
    apply congrArg ((orientableModelHomeomorph g n hv).symm ∘ Quot.mk (OrientableRel g n))
    apply Subtype.ext
    change polygonPlaneReflection g n w₀.val = reflectedAtPhase a w
    exact polygonReflection_matches_phase w
  obtain ⟨H,C,hC,hComp,hNear⟩ := exists_compact_change_matching_local_chart p H₀' H₁' E e
    a h0P hESource he₀ heCenter hCenter hReflect
  have hCommon : ∀ᶠ w in 𝓝 x, OrbitSurface.projection D w = H (OrbitSurface.projection G w) := by
    have hP0 : p.symm (p 0) = 0 := p.left_inv h0P
    have hInv : Tendsto p.symm (𝓝 (p 0)) (𝓝 0) := by
      have h := p.symm.continuousAt (p.map_source h0P)
      change Tendsto p.symm (𝓝 (p 0)) (𝓝 (p.symm (p 0))) at h
      rwa [hP0] at h
    have hn : ∀ᶠ q in 𝓝 (p 0), H q = E q := by
      filter_upwards [hInv.eventually hNear,p.open_target.mem_nhds (p.map_source h0P)] with q hq hqt
      rwa [p.right_inv hqt] at hq
    have hpX : Tendsto (OrbitSurface.projection G) (𝓝 x) (𝓝 (p 0)) :=
      hx ▸ (OrbitSurface.continuous_projection G).continuousAt
    filter_upwards [hpX.eventually hn,hE] with w hw hEW
    exact hEW.symm.trans hw.symm
  have hDeep (U : OrbitSurface G ≃ₜ OrbitSurface D) (ε : ParabolicCuspClass G ≃ J)
      (hMatch : ∀ c (p : (S).ends c), U p.val ∈ actualTargetClosedEndSets Δ F hs hd z hz (ε c))
      (hH : EqOn H (U.trans V) Cᶜ) :
      ∀ c, ∃ t : ℝ, ∀ p : (S).ends c, t ≤ (((S).chart c) p).1.val →
        H p.val ∈ actualTargetClosedEndSets Δ F hs hd z hz (ε c) := by
    let M := C ∪ U.symm '' K
    have hM : IsCompact M := hC.union (hK.image U.symm.continuous)
    have hFix : EqOn U H Mᶜ := by
      intro y hy
      have hyC : y ∉ C := fun h => hy (Or.inl h)
      have hyK : U y ∉ K := fun h => hy (Or.inr ⟨U y,h,U.symm_apply_apply y⟩)
      exact (hV hyK).symm.trans (hH hyC).symm
    exact (S).transport_after_compact_change U H
      (fun c => actualTargetClosedEndSets Δ F hs hd z hz (ε c)) M hM hFix
      (fun c => ⟨0,fun p _ => hMatch c p⟩)
  rcases hComp with hComp | hComp
  · refine ⟨ε₀,H,x,hCommon,hDeep H₀ ε₀ (fun c p => ?_) hComp⟩
    rw [hEnd₀]
    exact ((S).extendAngle ((T).reindex ε₀) θ₀ c p).property
  · refine ⟨ε₁,H,x,hCommon,hDeep H₁ ε₁ (fun c p => ?_) hComp⟩
    rw [hEnd₁]
    exact ((S).extendAngle ((T).reindex ε₁) θ₁ c p).property

end WP.V5.Local.MarkedReference
