import Papers.WP.Proof.Geometry.ProjectedDisplacementClosed
import Papers.WP.Proof.Geometry.ParabolicCylinder

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification

/-- The actual logarithmic height of the displacement horocycle. -/
def cuspCutHeight (q e : ℝ) : ℝ := Real.log (|q| / (2 * Real.sinh e))

theorem parabolic_closed_displacement_coordinate_height (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (z : ℍ) :
    dist z (A • z) ≤ 2 * e ↔ cuspCutHeight q e ≤ (cuspCoordinates P z).2 := by
  have hY : 0 < |q| / (2 * Real.sinh e) :=
    div_pos (abs_pos.mpr hq) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  have hdist : dist z (A • z) = dist (P⁻¹ • z) (q +ᵥ (P⁻¹ • z)) := by
    rw [← (isometry_smul ℍ P⁻¹).dist_eq]
    congr 1
    have hh : P⁻¹ • (A • z) = inFrame P A • (P⁻¹ • z) := by
      simp [inFrame, mul_smul]
    rw [hh, signed_unipotent_action _ q hform]
  rw [hdist, horizontal_displacement]
  change _ ↔ Real.log (|q| / (2 * Real.sinh e)) ≤ Real.log (P⁻¹ • z).im
  rw [Real.log_le_log_iff hY (P⁻¹ • z).im_pos]
  rw [div_le_iff₀ (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))]
  rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
  rw [div_le_iff₀ (mul_pos (by norm_num) (P⁻¹ • z).im_pos)]
  ring_nf

/-- The genuine parabolic displacement horoball has precisely the expected
closed horoball as its closure in the upper half plane. -/
theorem closure_parabolic_displacementRegion (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) :
    closure (displacementRegion A e) = {z : ℍ | dist z (A • z) ≤ 2 * e} := by
  have hs : displacementRegion A e =
      (fun z : ℍ => (cuspCoordinates P z).2) ⁻¹' Ioi (cuspCutHeight q e) := by
    ext z
    exact displacementRegion_coordinate_height P A q hform hq e he z
  have hop := isOpenMap_snd.comp (cuspCoordinates P).isOpenMap
  rw [hs]
  change closure ((Prod.snd ∘ cuspCoordinates P) ⁻¹' Ioi (cuspCutHeight q e)) = _
  rw [← hop.preimage_closure_eq_closure_preimage
    (continuous_snd.comp (cuspCoordinates P).continuous), closure_Ioi]
  ext z
  exact (parabolic_closed_displacement_coordinate_height P A q hform hq e he z).symm

/-- No additional limit points occur at the infinite end of the actual
projected cusp: closedness follows from genuine local finiteness of decks. -/
theorem closure_cuspRegion (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) :
    closure (OrbitSurface.projection Γ '' displacementRegion γ e) =
      closedDisplacementImage Γ γ (2 * e) := by
  apply subset_antisymm
  · apply closure_minimal _ (isClosed_closedDisplacementImage Γ γ _)
    apply Set.image_mono
    intro z hz
    change dist z ((γ : SL(2, ℝ)) • z) < 2 * e at hz
    exact hz.le
  · unfold closedDisplacementImage
    rw [← closure_parabolic_displacementRegion P γ q hform hq e he]
    exact image_closure_subset_closure_image (OrbitSurface.continuous_projection Γ)

/-- Strictly deeper actual cusp cuts have strictly larger logarithmic height. -/
theorem cuspCutHeight_strictAnti (q : ℝ) (hq : q ≠ 0) {e E : ℝ}
    (he : 0 < e) (heE : e < E) : cuspCutHeight q E < cuspCutHeight q e := by
  unfold cuspCutHeight
  apply Real.log_lt_log
  · exact div_pos (abs_pos.mpr hq)
      (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (he.trans heE)))
  · apply div_lt_div_of_pos_left (abs_pos.mpr hq)
      (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
    exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr heE) (by norm_num)

theorem parabolic_equal_displacement_coordinate_height (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (z : ℍ) :
    dist z (A • z) = 2 * e ↔ (cuspCoordinates P z).2 = cuspCutHeight q e := by
  have hle := parabolic_closed_displacement_coordinate_height P A q hform hq e he z
  have hlt := displacementRegion_coordinate_height P A q hform hq e he z
  change dist z (A • z) < 2 * e ↔ cuspCutHeight q e < (cuspCoordinates P z).2 at hlt
  constructor
  · intro h
    apply le_antisymm _ (hle.mp h.le)
    by_contra hn
    have hh := hlt.mpr (lt_of_not_ge hn)
    linarith
  · intro h
    apply le_antisymm (hle.mpr h.ge) _
    by_contra hn
    have hh := hlt.mp (lt_of_not_ge hn)
    linarith

end WP.Geometry.HyperbolicCusps
