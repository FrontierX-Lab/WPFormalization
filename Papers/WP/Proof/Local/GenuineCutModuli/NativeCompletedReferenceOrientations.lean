import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceProtectedEndDepth
import Papers.WP.Proof.Local.MarkedReference.ActualCommonGermQuotients

/-! Both possible local orientations of a compact pair comparison can
be realized with the same prescribed actual complete end labels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology ComplexConjugate

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open LeanEval.Topology.ClassificationOfSurfaces
open RelativeHomeomorphGerm PlanarDiskCollarGerm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd' : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "D" => pieceGroup Δ F z
local notation "K₀" => deepParabolicTruncation Γ d
local notation "M₀" => coreBoundary Γ d
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "M" => markedCoreBoundary Δ F hs hd' z hz hf
local notation "J" => markedIndex Δ F z
local notation "A" => actualTargetCompactSet Δ F z hz
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd' z hz

include hΓ in
/-- Before choosing the orientation, both completed comparisons match
all requested literal ends and carry the same compact core to the same
native compact cut. Their interior germs differ by the original reflection. -/
theorem exists_native_completed_reflected_reference_comparisons_preserve_radius {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n)
    (hValid : 1 ≤ g ∨ 1 ≤ n)
    (β : ParabolicCuspClass Γ ≃ J) :
    let S := actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
    ∃ (p : OpenPartialHomeomorph ℂ (OrbitSurface Γ))
      (H : Bool → OrbitSurface Γ ≃ₜ OrbitSurface D),
      p.source = ball 0 1 ∧ p.target ⊆ interior K₀ ∧
      p 0 = (referenceStockPoint Γ P hValid ⟨0,mem_ball_self zero_lt_one⟩).val ∧
      (∀ i, H i '' K₀ = A) ∧
      (∀ i c, H i '' S.ends c = (T).ends (β c)) ∧
      (∀ i, S.MapsRadius T β (H i)) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ),
        H true (p w) = H false (p (reflectedAtPhase (seamTurn g n) w)) := by
  let hSmall : d < 1/4 := hdF.trans_le fillCut_small
  let S := actualClosedCuspCylinders Γ d hd hSmall
  let reflection := polygonModelReflection g n hValid
  let P' : PairModel K₀ M₀ g n :=
    ⟨P.homeomorph.trans reflection,fun x => (P.mem_boundary_iff x).trans
      (polygonModelReflection_boundary g n hValid (P.homeomorph x))⟩
  let PAt (i : Bool) := if i then P' else P
  choose ε θ H hCore hEnd using fun i : Bool =>
    actual_matching_core_pairs_extend Δ F hs hd' z hz hf Γ hΓ d hd hSmall (PAt i) Q
  have hImg (i : Bool) : H i '' K₀ = A := by
    let f := (PAt i).homeomorph.trans (Q.homeomorph.symm.trans (actualTargetCompactHomeomorph Δ F z hz))
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [hCore i ⟨x,hx⟩]
      exact (f ⟨x,hx⟩).property
    · intro x hx
      obtain ⟨y,hy⟩ := f.surjective ⟨x,hx⟩
      exact ⟨y.val,y.property,(hCore i y).trans (congrArg Subtype.val hy)⟩
  have hEndImg (i : Bool) (c : ParabolicCuspClass Γ) :
      H i '' S.ends c = (T).ends (ε i c) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [hEnd i c ⟨x,hx⟩]
      exact ((S.extendAngle ((T).reindex (ε i)) (θ i) c) ⟨x,hx⟩).property
    · intro x hx
      obtain ⟨y,hy⟩ := (S.extendAngle ((T).reindex (ε i)) (θ i) c).surjective ⟨x,hx⟩
      exact ⟨y.val,y.property,(hEnd i c y).trans (congrArg Subtype.val hy)⟩
  obtain ⟨p,hp,hP⟩ := referenceStockChart Γ P hValid
  have hp0 : 0 ∈ p.source := hp.symm ▸ mem_ball_self zero_lt_one
  have hpT : p.target ⊆ K₀ := by
    intro x hx
    have hx' : p.symm x ∈ ball (0 : ℂ) 1 := hp ▸ p.map_target hx
    have he := hP ⟨p.symm x,hx'⟩
    rw [p.right_inv hx] at he
    exact he.symm ▸ (referenceStockPoint Γ P hValid ⟨p.symm x,hx'⟩).property
  have hOut (c : ParabolicCuspClass Γ) : p 0 ∉ closure (cuspClassRegionAt Γ d c) := by
    intro h
    obtain ⟨x,hx,hc⟩ := mem_closure_iff.mp h p.target p.open_target (p.map_source hp0)
    have hK : x ∈ K₀ := hpT hx
    change x ∉ parabolicThinPart Γ d at hK
    rw [parabolicThinPart_eq_cuspClassRegions] at hK
    exact hK (mem_iUnion.mpr ⟨c,hc⟩)
  let σ (i : Bool) := β.trans (ε i).symm
  choose G hG hGC hGR hFix using fun i : Bool =>
    exists_reference_completed_cusp_permutation_preserves_radius Γ hΓ d hd hdF (σ i) (p 0) hOut
  let W (i : Bool) := (G i).trans (H i)
  refine ⟨p,W,hp,interior_maximal hpT p.open_target,hP ⟨0,mem_ball_self zero_lt_one⟩,
    fun i => ?_,fun i c => ?_,fun i => ?_,?_⟩
  · change ((H i) ∘ (G i)) '' K₀ = A
    rw [image_comp,hG,hImg]
  · change ((H i) ∘ (G i)) '' S.ends c = (T).ends (β c)
    rw [image_comp,hGC,hEndImg]
    change (T).ends ((ε i) ((ε i).symm (β c))) = _
    rw [(ε i).apply_symm_apply]
  · have hRadius := S.mapsRadius_of_extendAngle T (ε i) (θ i) (H i) (hEnd i)
    have hR := ClosedCylinderEnds.MapsRadius.comp S S T (hGR i) hRadius
    have hσβ : (ε i) ∘ (σ i) = β := funext fun c => (ε i).apply_symm_apply (β c)
    rw [hσβ] at hR
    exact hR
  · let a := seamTurn g n
    let r := reflectedAtPhase a
    have Hr : Tendsto r (𝓝 (0 : ℂ)) (𝓝 0) := by
      have he := r.continuous.continuousAt (x := (0 : ℂ))
      change Tendsto r (𝓝 0) (𝓝 (r 0)) at he
      simpa only [r,reflectedAtPhase_zero] using he
    have hpt : Tendsto p (𝓝 (0 : ℂ)) (𝓝 (p 0)) := p.continuousAt hp0
    have hrt : Tendsto (fun w => p (r w)) (𝓝 (0 : ℂ)) (𝓝 (p 0)) := hpt.comp Hr
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : 0 < (1 : ℝ))),
      hpt.eventually (hFix true),hrt.eventually (hFix false)] with w hw hTrue hFalse
    have hw' : r w ∈ ball 0 1 := by
      rw [mem_ball_zero_iff,show ‖r w‖ = ‖w‖ from reflectedAtPhase_norm a w]
      exact mem_ball_zero_iff.mp hw
    let w₀ : ball (0 : ℂ) 1 := ⟨w,hw⟩
    let w₁ : ball (0 : ℂ) 1 := ⟨r w,hw'⟩
    change H true (G true (p w₀.val)) = H false (G false (p w₁.val))
    rw [hTrue,hFalse,hP w₀,hP w₁,hCore,hCore]
    apply congrArg (fun t => ((actualTargetCompactHomeomorph Δ F z hz) (Q.homeomorph.symm t)).val)
    change reflection (P.homeomorph (referenceStockPoint Γ P hValid w₀)) =
      P.homeomorph (referenceStockPoint Γ P hValid w₁)
    rw [referenceStockPoint,referenceStockPoint,P.homeomorph.apply_symm_apply,P.homeomorph.apply_symm_apply]
    rw [show stockInteriorProjection g n w₀ =
      Quot.mk (OrientableRel g n) ⟨w₀.val,ball_subset_closedBall hw⟩ from rfl,
      polygonModelReflection_representative]
    apply congrArg ((orientableModelHomeomorph g n hValid).symm ∘ Quot.mk (OrientableRel g n))
    apply Subtype.ext
    exact polygonReflection_matches_phase w

include hΓ in
/-- The two comparisons with opposite local orientation at the prescribed chart. -/
theorem exists_native_completed_reflected_reference_comparisons {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n)
    (hValid : 1 ≤ g ∨ 1 ≤ n)
    (β : ParabolicCuspClass Γ ≃ J) :
    let S := actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
    ∃ (p : OpenPartialHomeomorph ℂ (OrbitSurface Γ))
      (H : Bool → OrbitSurface Γ ≃ₜ OrbitSurface D),
      p.source = ball 0 1 ∧ p.target ⊆ interior K₀ ∧
      p 0 = (referenceStockPoint Γ P hValid ⟨0,mem_ball_self zero_lt_one⟩).val ∧
      (∀ i, H i '' K₀ = A) ∧
      (∀ i c, H i '' S.ends c = (T).ends (β c)) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ),
        H true (p w) = H false (p (reflectedAtPhase (seamTurn g n) w)) := by
  obtain ⟨p,H,hS,hT,hZ,hCore,hEnds,_,hGerm⟩ :=
    exists_native_completed_reflected_reference_comparisons_preserve_radius Γ hΓ d hd hdF
      Δ F hs hd' z hz hf P Q hValid β
  exact ⟨p,H,hS,hT,hZ,hCore,hEnds,hGerm⟩

end WP.V5.Local.MarkedReference
