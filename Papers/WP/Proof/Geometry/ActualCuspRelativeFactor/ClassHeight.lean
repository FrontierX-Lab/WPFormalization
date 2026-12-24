import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Smooth
import Papers.WP.Proof.Geometry.CuspClassLocalFiniteness

/-! The normalized height in every original parabolic cusp, including on
infinite-area quotients. Its value is read from an actual primitive deck
displacement and agrees for every allowed lift and frame. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.CuspRelative
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.UniformCusps

theorem normalized_height_of_parabolic_displacement (P A : SL(2, ℝ)) (b : ℝ)
    (hb : b ≠ 0) (hA : inFrame P A = unipotent b ∨ inFrame P A = -unipotent b) (z : ℍ) :
    uniformHeight (dist z (A • z) / 2) = (P⁻¹ • z).im / |b| := by
  have hd : dist z (A • z) = dist (P⁻¹ • z) (inFrame P A • (P⁻¹ • z)) := by
    rw [← (isometry_smul ℍ P⁻¹).dist_eq z (A • z)]
    congr 1
    simp only [inFrame,mul_smul,smul_inv_smul]
  rw [hd,signed_unipotent_action _ _ hA,horizontal_displacement,mul_div_cancel_left₀ _ (by norm_num),
    uniformHeight,Real.sinh_arsinh]
  field_simp [(P⁻¹ • z).im_ne_zero,abs_ne_zero.mpr hb]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem parabolic_displacement_of_same_outer_point {γ : Γ} (hγ : γ ∈ primitiveParabolics Γ)
    {u v : ℍ} (hu : u ∈ displacementRegion γ (1/4)) (hv : v ∈ displacementRegion γ (1/4))
    (h : OrbitSurface.projection Γ u = OrbitSurface.projection Γ v) :
    dist u ((γ : SL(2, ℝ)) • u) = dist v ((γ : SL(2, ℝ)) • v) := by
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ u v).mp h
  change (a : SL(2, ℝ)) • u = v at ha
  obtain ⟨m,hm⟩ := parabolic_identification_is_power Γ γ hγ.1 hγ.2.1 hγ.2.2 (1/4) le_rfl
    a u hu (ha.symm ▸ hv)
  have hcomm : (γ : SL(2, ℝ)) * (a : SL(2, ℝ)) = (a : SL(2, ℝ)) * (γ : SL(2, ℝ)) := by
    rw [hm,Subgroup.coe_zpow]
    exact (Commute.refl (γ : SL(2, ℝ))).zpow_right m
  rw [← ha,← mul_smul,hcomm,mul_smul,(isometry_smul ℍ (a : SL(2, ℝ))).dist_eq]

/-- The height of the same genuine point in the selected parabolic class,
normalized to primitive width one. -/
def groupCuspHeight (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ)
    (hx : x ∈ cuspClassRegionAt Γ (1/4) c) : ℝ := by
  rw [cuspClassRegionAt_representative] at hx
  let γ := (cuspClassPrimitive Γ c).val
  let z := hx.choose
  exact uniformHeight (dist z ((γ : SL(2, ℝ)) • z) / 2)

theorem groupCuspHeight_projection (c : ParabolicCuspClass Γ) (z : ℍ)
    (hz : z ∈ displacementRegion (cuspClassPrimitive Γ c).val (1/4))
    (hx : OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ (1/4) c) :
    groupCuspHeight Γ c (OrbitSurface.projection Γ z) hx =
      uniformHeight (dist z (((cuspClassPrimitive Γ c).val : SL(2, ℝ)) • z) / 2) := by
  let γ := cuspClassPrimitive Γ c
  have hMem : OrbitSurface.projection Γ z ∈ cuspRegion Γ (1/4) γ.val := by
    rwa [← cuspClassRegionAt_representative]
  unfold groupCuspHeight
  change uniformHeight (dist hMem.choose ((γ.val : SL(2, ℝ)) • hMem.choose) / 2) = _
  rw [parabolic_displacement_of_same_outer_point Γ γ.property hMem.choose_spec.1 hz hMem.choose_spec.2]

theorem groupCuspHeight_frame (c : ParabolicCuspClass Γ) (z : ℍ)
    (hz : z ∈ displacementRegion (cuspClassPrimitive Γ c).val (1/4))
    (hx : OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ (1/4) c) :
    groupCuspHeight Γ c (OrbitSurface.projection Γ z) hx =
      ((cuspClassFrame Γ c)⁻¹ • z).im / |cuspClassShift Γ c| := by
  rw [groupCuspHeight_projection Γ c z hz hx]
  exact normalized_height_of_parabolic_displacement _ _ _ (cuspClassShift_ne_zero Γ c)
    (cuspClassFrame_form Γ c) z

private lemma deck_displacement_inv (A : SL(2, ℝ)) (z : ℍ) :
    dist z (A⁻¹ • z) = dist z (A • z) := by
  rw [← (isometry_smul ℍ A).dist_eq z (A⁻¹ • z),smul_inv_smul,dist_comm]

/-- The actual primitive supplied by any other frame of the SAME cusp
reads exactly the same physical height. Orientation may reverse. -/
theorem groupCuspHeight_of_primitive (c : ParabolicCuspClass Γ) (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ)
    (hClass : cuspClassRegionAt Γ (1/4) c = cuspRegion Γ (1/4) γ)
    (z : ℍ) (hz : z ∈ displacementRegion γ (1/4))
    (hx : OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ (1/4) c) :
    groupCuspHeight Γ c (OrbitSurface.projection Γ z) hx =
      uniformHeight (dist z ((γ : SL(2, ℝ)) • z) / 2) := by
  let δ := cuspClassPrimitive Γ c
  rw [cuspClassRegionAt_representative] at hClass
  obtain ⟨a,ha⟩ := (cuspRegion_eq_iff_conjugate_or_inverse Γ (1/4) (by norm_num) le_rfl
    δ.val γ δ.property hγ).mp hClass
  let u : ℍ := (a : SL(2, ℝ))⁻¹ • z
  have hz_u : (a : SL(2, ℝ)) • u = z := smul_inv_smul (a : SL(2, ℝ)) z
  have hproj : OrbitSurface.projection Γ u = OrbitSurface.projection Γ z :=
    OrbitSurface.projection_smul Γ a⁻¹ z
  have hconj (b : Γ) (h : γ = a * b * a⁻¹) :
      dist z ((γ : SL(2, ℝ)) • z) = dist u ((b : SL(2, ℝ)) • u) := by
    calc
      _ = dist ((a : SL(2, ℝ)) • u) ((a : SL(2, ℝ)) • ((b : SL(2, ℝ)) • u)) := by
        rw [← hz_u,h]
        simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]
      _ = _ := (isometry_smul ℍ (a : SL(2, ℝ))).dist_eq _ _
  have hd : dist z ((γ : SL(2, ℝ)) • z) = dist u ((δ.val : SL(2, ℝ)) • u) := by
    rcases ha with h | h
    · exact hconj δ.val h
    · rw [hconj δ.val⁻¹ h,Subgroup.coe_inv,deck_displacement_inv]
  have hu : u ∈ displacementRegion δ.val (1/4) := by
    change dist u ((δ.val : SL(2, ℝ)) • u) < 2 * (1/4)
    rw [← hd]
    exact hz
  have hm : OrbitSurface.projection Γ u ∈ cuspClassRegionAt Γ (1/4) c := hproj.symm ▸ hx
  have h := groupCuspHeight_projection Γ c u hu hm
  rw [← hd] at h
  have hPoints : (⟨OrbitSurface.projection Γ u,hm⟩ : cuspClassRegionAt Γ (1/4) c) =
      ⟨OrbitSurface.projection Γ z,hx⟩ := Subtype.ext hproj
  exact (congrArg (fun p : cuspClassRegionAt Γ (1/4) c => groupCuspHeight Γ c p.val p.property)
    hPoints).symm.trans h

private theorem parabolic_displacement_iff_normalized_height (P A : SL(2, ℝ)) (b : ℝ)
    (hb : b ≠ 0) (hA : inFrame P A = unipotent b ∨ inFrame P A = -unipotent b)
    {e : ℝ} (he : 0 < e) (z : ℍ) :
    z ∈ displacementRegion A e ↔ uniformHeight e < (P⁻¹ • z).im / |b| := by
  have him : (P • (P⁻¹ • z)) = z := smul_inv_smul P z
  conv_lhs => rw [← him,displacementRegion_inFrame]
  change dist (P⁻¹ • z) (inFrame P A • (P⁻¹ • z)) < 2 * e ↔ _
  rw [← signed_mem_horoball_iff _ b e hA he]
  change |b| / (2 * Real.sinh e) < (P⁻¹ • z).im ↔ _
  rw [lt_div_iff₀ (abs_pos.mpr hb)]
  simp only [uniformHeight,div_eq_mul_inv,one_mul,mul_comm]

/-- Strict cuts of the literal normalized height are exactly the original
physical displacement cuts, at any depth inside the quarter-cusp buffer. -/
theorem groupCuspHeight_gt_iff (c : ParabolicCuspClass Γ) {x : OrbitSurface Γ}
    (hx : x ∈ cuspClassRegionAt Γ (1/4) c) {e : ℝ} (he : 0 < e) (heq : e ≤ 1/4) :
    uniformHeight e < groupCuspHeight Γ c x hx ↔ x ∈ cuspClassRegionAt Γ e c := by
  let γ := cuspClassPrimitive Γ c
  let P := cuspClassFrame Γ c
  let b := cuspClassShift Γ c
  have hb : b ≠ 0 := cuspClassShift_ne_zero Γ c
  have hA := cuspClassFrame_form Γ c
  have hx' : x ∈ cuspRegion Γ (1/4) γ.val := by
    rwa [← cuspClassRegionAt_representative]
  rw [cuspClassRegionAt_representative]
  constructor
  · obtain ⟨z,hz,rfl⟩ := hx'
    intro h
    refine ⟨z, ?_, rfl⟩
    rw [groupCuspHeight_frame Γ c z hz] at h
    exact (parabolic_displacement_iff_normalized_height P γ.val b hb hA he z).mpr h
  · rintro ⟨z,hz,rfl⟩
    have hz' : z ∈ displacementRegion γ.val (1/4) :=
      (show dist z ((γ.val : SL(2, ℝ)) • z) < 2 * e from hz).trans_le
        (mul_le_mul_of_nonneg_left heq (by norm_num))
    rw [groupCuspHeight_frame Γ c z hz']
    exact (parabolic_displacement_iff_normalized_height P γ.val b hb hA he z).mp hz

end WP.V5.Spectral.CuspRelative
