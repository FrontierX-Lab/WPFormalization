import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalClosedSideFluxAtlas
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalBoundaryChartOrientationFactor

/-! Compare the signed equation on the original side with the actual
graph direction in each original boundary chart. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Filter Function Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "π" => OrbitSurface.projection Γ
local notation "φ" => (π ∘ originalLogHeightChart.symm)
local notation "Dlog" D => (φ ⁻¹' interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D)))

/-- In the physical interior the frontier of the original lifted side
consists exactly of the lifts of its given original contours. -/
theorem original_closed_side_frontier_eq_lifted_contours
    {n : ℕ} (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C))
    (hD : IsOpen D) (hReg : interior (closure D) = D) (hFront : frontier D = ⋃ i, (f i).trace)
    (p : ℝ × ℝ) (hp : φ p ∈ interior (imageDomain Γ C)) :
    p ∈ frontier (Dlog D) ↔ φ p ∈ ⋃ i, (Subtype.val : Space Γ C → OrbitSurface Γ) '' (f i).trace := by
  let E := interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
  let z : Space Γ C := ⟨φ p,interior_subset hp⟩
  have hφ := (OrbitSurface.continuous_projection Γ).comp originalLogHeightChart.symm.continuous
  have hφO := (OrbitSurface.projection_isCoveringMap Γ).isOpenMap.comp originalLogHeightChart.symm.isOpenMap
  obtain ⟨hE,hEreg,hSide⟩ := regular_relative_side_ambient_interior (imageDomain Γ C) D hD hReg
  obtain ⟨_,_,hF⟩ := regular_open_pullback_frontier φ hφ hφO E hE hEreg
  change p ∈ frontier (φ ⁻¹' E) ↔ _
  rw [hF,mem_preimage]
  change z.val ∈ frontier E ↔ _
  rw [(hSide z hp).2,hFront]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,z,hi,rfl⟩
  · intro h
    obtain ⟨i,w,hw,he⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,(show w = z from Subtype.ext he) ▸ hw⟩

private theorem real_sign_agrees_of_positive_zero (a b : ℝ)
    (hP : 0 < a ↔ 0 < b) (hZ : a = 0 ↔ b = 0) :
    SignType.sign a = SignType.sign b := by
  by_cases hp : 0 < a
  · rw [_root_.sign_pos hp,_root_.sign_pos (hP.mp hp)]
  · by_cases hz : a = 0
    · rw [hz,hZ.mp hz]
    · have ha : a < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      have hb : b < 0 := lt_of_le_of_ne (le_of_not_gt fun h => hp (hP.mpr h))
        (fun h => hz (hZ.mpr h))
      rw [_root_.sign_neg ha,_root_.sign_neg hb]

/-- In every actual boundary chart the horizontal direction and the
selected side orientation give the original common contour sign. -/
theorem OriginalClosedSideBoundaryChart.actual_chart_orientation_eq_contour_sign
    {n : ℕ} {f : Fin n → ClosedLoop (Space Γ C)} {q : Fin n → ℝ → ℍ}
    (D : Set (Space Γ C)) (hD : IsOpen D) (hReg : interior (closure D) = D)
    (hFront : frontier D = ⋃ i, (f i).trace)
    {S : Set (ℝ × ℝ)} (c : OriginalClosedSideBoundaryChart f q (Dlog D) S)
    (hS : IsOpen S) (hSI : φ '' S ⊆ interior (imageDomain Γ C))
    (hq : ContDiff ℝ ∞ (fun l => (q c.component l : ℂ)))
    (hqr : ∀ l, deriv (fun r => (q c.component r : ℂ)) l ≠ 0)
    (hqTrace : ∀ l, π (q c.component l) ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) '' (f c.component).trace)
    (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (hU : IsOpen U) (hu : ContDiff ℝ ∞ u)
    (hFU : φ ⁻¹' (⋃ i, (Subtype.val : Space Γ C → OrbitSurface Γ) '' (f i).trace) ⊆ U)
    (hUI : U ⊆ φ ⁻¹' interior (imageDomain Γ C))
    (hLevel : ∀ p ∈ U, (0 < u p ↔ p ∈ Dlog D) ∧
      (u p = 0 ↔ p ∈ frontier (Dlog D)) ∧
      (p ∈ frontier (Dlog D) → fderiv ℝ u p ≠ 0))
    (s : ℝ) (hs : |s| = 1)
    (hOri : ∀ t : ℝ, 0 < s * fderiv ℝ u (originalLogHeightChart (q c.component t))
      (originalLeftNormal (deriv (fun l => originalLogHeightChart (q c.component l)) t))) :
    let θ (l : ℝ) := (c.coordinates (originalLogHeightChart (c.shift • q c.component l))).1
    (if c.above then 1 else -1 : ℝ) * (if θ c.first ≤ θ c.last then 1 else -1 : ℝ) = s := by
  let p (l : ℝ) := originalLogHeightChart (q c.component l)
  let r (l : ℝ) := originalLogHeightChart (c.shift • q c.component l)
  let M := originalLogHeightFrame (c.shift : SL(2, ℝ))
  have hR : r = M ∘ p := by
    funext t
    change originalLogHeightChart (c.shift • q c.component t) =
      originalLogHeightChart ((c.shift : SL(2, ℝ)) •
        originalLogHeightChart.symm (originalLogHeightChart (q c.component t)))
    rw [originalLogHeightChart.symm_apply_apply]
    rfl
  have hπ (p : ℝ × ℝ) : φ (M p) = φ p := by
    change π (originalLogHeightChart.symm (originalLogHeightChart
      ((c.shift : SL(2, ℝ)) • originalLogHeightChart.symm p))) = _
    rw [originalLogHeightChart.symm_apply_apply]
    exact OrbitSurface.projection_smul Γ c.shift _
  have hpπ (t : ℝ) : φ (p t) = π (q c.component t) := by
    change π (originalLogHeightChart.symm (originalLogHeightChart (q c.component t))) = _
    rw [originalLogHeightChart.symm_apply_apply]
  have hLift (t : ℝ) : φ (p t) ∈ ⋃ i, Subtype.val '' (f i).trace := by
    rw [hpπ]
    exact mem_iUnion.mpr ⟨c.component,hqTrace t⟩
  have hpU (t : ℝ) : p t ∈ U := hFU (hLift t)
  have hrLift (t : ℝ) : φ (r t) ∈ ⋃ i, Subtype.val '' (f i).trace := by
    rw [hR]
    change φ (M (p t)) ∈ _
    rw [hπ]
    exact hLift t
  have hrU (t : ℝ) : r t ∈ U := hFU (hrLift t)
  have hF (p : ℝ × ℝ) (hp : p ∈ U) :
      p ∈ frontier (Dlog D) ↔ φ p ∈ ⋃ i, Subtype.val '' (f i).trace :=
    original_closed_side_frontier_eq_lifted_contours D f hD hReg hFront p (hUI hp)
  have hu0 (t : ℝ) : u (p t) = 0 :=
    (hLevel _ (hpU t)).2.1.mpr ((hF _ (hpU t)).mpr (hLift t))
  have hr0 (t : ℝ) : u (r t) = 0 :=
    (hLevel _ (hrU t)).2.1.mpr ((hF _ (hrU t)).mpr (hrLift t))
  have hrReg (t : ℝ) : fderiv ℝ u (r t) ≠ 0 :=
    (hLevel _ (hrU t)).2.2 ((hF _ (hrU t)).mpr (hrLift t))
  have hpC := contDiff_originalLogHeightChart_comp (q c.component) hq
  have hM := contDiff_originalLogHeightFrame (c.shift : SL(2, ℝ))
  have hrc : ContDiff ℝ ∞ r := hR.symm ▸ hM.comp hpC
  have hShiftSign : ∀ᶠ z in 𝓝 (p c.center), SignType.sign (u z) = SignType.sign (u (M z)) := by
    have hMU : M (p c.center) ∈ U := by
      have h := hrU c.center
      rwa [hR] at h
    filter_upwards [hU.mem_nhds (hpU c.center),hM.continuous.continuousAt (hU.mem_nhds hMU)] with z hz hz'
    apply real_sign_agrees_of_positive_zero
    · rw [(hLevel z hz).1,(hLevel (M z) hz').1]
      let E := interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
      change φ z ∈ E ↔ φ (M z) ∈ E
      rw [hπ]
    · rw [(hLevel z hz).2.1,(hLevel (M z) hz').2.1,hF z hz,hF (M z) hz',hπ]
  have hShiftOrientation : 0 < s * fderiv ℝ u (r c.center) (originalLeftNormal (deriv r c.center)) := by
    rw [hR]
    apply original_contour_orientation_pos_after_deck_change (c.shift : SL(2, ℝ)) u p c.center s
      (hu.of_le (by simp)) (hpC.of_le (by simp))
      (original_log_height_derivative_ne_zero _ hq _ (hqr c.center))
      (Eventually.of_forall hu0)
    · exact Eventually.of_forall fun t => (congrArg u (congrFun hR t).symm).trans (hr0 t)
    · have h := hrReg c.center
      rw [hR] at h
      exact h
    · exact hShiftSign
    · exact hOri c.center
  have hqShift : ContDiff ℝ ∞ (fun t => ((c.shift • q c.component t : ℍ) : ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun t => contDiffAt_moebius_curve (c.shift : SL(2, ℝ))
      (hq.contDiffAt (x := t))
  have hqRShift : deriv (fun t => ((c.shift • q c.component t : ℍ) : ℂ)) c.center ≠ 0 :=
    (contDiff_regular_actual_mobius_lift (c.shift : SL(2, ℝ)) (q c.component) hq hqr).2 c.center
  have hCurve : ∀ᶠ l in 𝓝 c.center, (c.coordinates (r l)).2 = c.graph (c.coordinates (r l)).1 := by
    filter_upwards [isOpen_Ioo.mem_nhds c.center_in_arc] with l hl
    exact c.curve_graph l (Ioo_subset_Icc_self hl)
  have hCompare : ∀ᶠ z in 𝓝 (r c.center),
      SignType.sign (u z) = SignType.sign
        ((if c.above then 1 else -1 : ℝ) * ((c.coordinates z).2-c.graph (c.coordinates z).1)) := by
    filter_upwards [hS.mem_nhds c.center_in_sheet,hU.mem_nhds (hrU c.center)] with z hz hzu
    have hI : φ z ∈ interior (imageDomain Γ C) := hSI ⟨z,hz,rfl⟩
    apply real_sign_agrees_of_positive_zero
    · rw [(hLevel z hzu).1,c.side z hz]
      cases b : c.above <;> simp [b,sub_pos,sub_neg]
    · rw [(hLevel z hzu).2.1,original_closed_side_frontier_eq_lifted_contours D f hD hReg hFront z hI]
      have hf : (φ z ∈ ⋃ i, Subtype.val '' (f i).trace) ↔ φ z ∈ Subtype.val '' (f c.component).trace := by
        constructor
        · intro h
          obtain ⟨i,hi⟩ := mem_iUnion.mp h
          by_cases he : i = c.component
          · exact he ▸ hi
          · exact (c.other_traces_avoided i he z hz hi).elim
        · intro h
          exact mem_iUnion.mpr ⟨c.component,h⟩
      rw [hf,c.on_graph z hz]
      cases b : c.above <;> simp [b,sub_eq_zero] <;> exact eq_comm
  exact original_graph_parameter_sign_eq_side_orientation c.coordinates c.coordinates_positive c.graph
    (c.graph_smooth.of_le (by simp)) c.above r (hrc.of_le (by simp)) c.center c.first c.last s
    (c.center_in_arc.1.trans c.center_in_arc.2)
    (original_log_height_derivative_ne_zero _ hqShift _ hqRShift) u
    (hu.differentiable (by simp) (r c.center)) (Eventually.of_forall hr0) hCurve
    c.horizontal_monotone hCompare hs hShiftOrientation

end WP.Spectral.RelativeGeodesic
