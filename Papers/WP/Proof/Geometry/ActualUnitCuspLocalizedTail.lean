import Papers.WP.Proof.Geometry.ActualUnitCuspCanonicalProjection
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldGroupDepth

/-! Long displacements with vertical feet in a Borel target have exponentially
small physical area relative to its projected area, also with infinitely many
cusps. The estimate is on the original metric and original area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Function Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicModel.Axial
open HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspRelative

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem actual_unit_projector_measurable (T : OrbitSurface Γ → OrbitSurface Γ)
    (hT : IsUnitCuspProjector Γ T) : Measurable T := by
  obtain ⟨g,P,hClass,hFrame,V,hV,hVert,hId,hRange,_,_⟩ :=
    actual_complete_unit_cusp_projection_area Γ
  have he := actual_unit_cusp_projector_unique Γ T V hT
    (actual_unit_cusp_projector_spec Γ g P V hClass hFrame hVert hId hRange)
  exact he ▸ hV

/-- The original short parabolic observation reads the root projection
depth in the unit horocycle convention after changing the origin of depth. -/
theorem actual_unit_projector_depth_le_iff_original_core
    (T : OrbitSurface Γ → OrbitSurface Γ) (hT : IsUnitCuspProjector Γ T)
    (u : ℝ) (hu : 0 ≤ u) (o : OrbitSurface Γ) :
    dist o (T o) ≤ u ↔ o ∈ groupRootDepthCore Γ (u + Real.log capCircumference) := by
  obtain ⟨g,P,hClass,hFrame,V,_,hVert,hId,hRange,_,_⟩ :=
    actual_complete_unit_cusp_projection_area Γ
  have he := actual_unit_cusp_projector_unique Γ T V hT
    (actual_unit_cusp_projector_spec Γ g P V hClass hFrame hVert hId hRange)
  subst V
  let τ := u + Real.log capCircumference
  have hτ : 2 * Real.sinh (rootDepthParameter τ) = Real.exp (-u) := by
    rw [root_depth_circumference]
    dsimp only [τ]
    rw [neg_add,Real.exp_add,Real.exp_neg (Real.log capCircumference),Real.exp_log capCircumference_pos]
    rw [mul_left_comm,mul_inv_cancel₀ capCircumference_pos.ne',mul_one]
  have hReg (c : ParabolicCuspClass Γ) :
      OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (Real.exp u)) =
        cuspClassRegionAt Γ (rootDepthParameter τ) c := by
    have hBody : horoball 1 (rootDepthParameter τ) = {z : ℍ | Real.exp u < z.im} := by
      ext z
      change |(1:ℝ)| / (2 * Real.sinh (rootDepthParameter τ)) < z.im ↔ Real.exp u < z.im
      rw [abs_one,hτ,one_div,← Real.exp_neg,neg_neg]
    conv_rhs => rw [← hClass c,cuspClassRegionAt_mk,cuspRegion,
      displacementRegion_horoball (P c) (g c).val 1 (rootDepthParameter τ)
        (root_depth_parameter_pos τ) (hFrame c),hBody]
    apply Set.Subset.antisymm
    · exact image_mono (image_mono fun _ hz => hz.2)
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      obtain ⟨n,hn⟩ := exists_integer_horizontal_reduce 1 z.re (by norm_num)
      refine ⟨P c • ((n : ℝ) +ᵥ z),⟨_,⟨?_,?_⟩,rfl⟩,?_⟩
      · simpa only [UpperHalfPlane.vadd_re,add_comm,abs_one,mul_one] using hn
      · rw [UpperHalfPlane.vadd_im]
        exact hz
      · have hd := framed_parabolic_zpow (P c) ((g c).val : SL(2,ℝ)) 1 (hFrame c) n z
        rw [mul_one] at hd
        rw [← hd]
        exact OrbitSurface.projection_smul Γ ((g c).val ^ n) (P c • z)
  have hTail := actual_unit_cusp_displacement_superlevel Γ g P T hFrame hVert hId hRange u hu
  simp_rw [hReg] at hTail
  change dist o (T o) ≤ u ↔ o ∉ ⋃ c, cuspClassRegionAt Γ (rootDepthParameter τ) c
  rw [← hTail]
  exact not_lt.symm

/-- The vertical feet of points in a raw ball lie in a bounded projected
window. The root can lie anywhere in the original surface. -/
theorem actual_unit_projector_feet_in_ball
    (T : OrbitSurface Γ → OrbitSurface Γ) (hT : IsUnitCuspProjector Γ T)
    (o : OrbitSurface Γ) (R : ℝ) :
    closedBall o R ⊆ T ⁻¹' closedBall o (2*R+dist o (T o)) := by
  intro x hx
  have hNear := (hT.2 x (T o) (mem_range_self o)).1
  have hDist := dist_triangle x o (T o)
  have hFoot := dist_triangle (T x) x o
  rw [dist_comm (T x) x] at hFoot
  change dist (T x) o ≤ _
  have hRaw := mem_closedBall.mp hx
  linarith only [hNear,hDist,hFoot,hRaw]

/-- The bad transport admitted by any fixed set of actual vertical feet
has an exponentially small fraction of its projected mass. -/
theorem actual_unit_projector_localized_displacement_tail
    (T : OrbitSurface Γ → OrbitSurface Γ) (hT : IsUnitCuspProjector Γ T)
    (u : ℝ) (hu : 0 ≤ u) (B : Set (OrbitSurface Γ)) (hB : MeasurableSet B) :
    OrbitSurface.area Γ {x | u < dist x (T x) ∧ T x ∈ B} ≤
      ENNReal.ofReal (Real.exp (-u)) * ((OrbitSurface.area Γ).map T) B := by
  classical
  obtain ⟨g,P,hClass,hFrame,V,hV,hVert,hId,hRange,_,hArea⟩ :=
    actual_complete_unit_cusp_projection_area Γ
  have he := actual_unit_cusp_projector_unique Γ T V hT
    (actual_unit_cusp_projector_spec Γ g P V hClass hFrame hVert hId hRange)
  subst V
  let ι := ParabolicCuspClass Γ
  let _ : Countable ι := Function.Surjective.countable
    (f := Quotient.mk (parabolicCuspSetoid Γ)) Quotient.mk_surjective
  let μ := OrbitSurface.area Γ
  let a := ENNReal.ofReal (Real.exp (-u))
  let C (c : ι) (Y : ℝ) := OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 Y)
  let U (c : ι) := physicalHorocyclePoint Γ (P c) 1 (by norm_num) ⁻¹' B
  let S (c : ι) := UpperHalfPlane.re ⁻¹' U c ∩ horoballStrip 1 (Real.exp u)
  let D (c : ι) := OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' S c)
  let ν (c : ι) := physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)
  have hExp : 1 ≤ Real.exp u := Real.one_le_exp hu
  have hSsub (c : ι) : S c ⊆ horoballStrip 1 1 :=
    fun _ hz => ⟨hz.2.1,hExp.trans_lt hz.2.2⟩
  have hInj (c : ι) := actual_unit_cusp_period_injective Γ (P c) (g c).val (g c).property (hFrame c)
  have hDis : Pairwise (Disjoint on (fun c => C c 1)) := by
    intro c d hcd
    apply actual_distinct_unit_cusp_disjoint Γ (P c) (P d) _ _ (g c).property (g d).property
      (hFrame c) (hFrame d)
    intro he
    have hh := (parabolicCuspClass_eq_iff Γ (g c) (g d)).mpr he
    rw [hClass c,hClass d] at hh
    exact hcd hh
  have hU (c : ι) : MeasurableSet (U c) :=
    (continuous_physicalHorocyclePoint Γ (P c) 1 (by norm_num)).measurable hB
  have hS (c : ι) : MeasurableSet (S c) :=
    (UpperHalfPlane.continuous_re.measurable (hU c)).inter (measurableSet_horoballStrip _ _)
  have hFrameS (c : ι) : MeasurableSet ((fun z : ℍ => P c • z) '' S c) :=
    (Homeomorph.smul (P c) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr (hS c)
  have hImageInj (c : ι) := (hInj c).mono (image_mono (hSsub c))
  have hDMeasure (c : ι) : MeasurableSet (D c) :=
    (hFrameS c).image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn (hImageInj c)
  have hDsub (c : ι) : D c ⊆ C c 1 := image_mono (image_mono (hSsub c))
  have hDDis : Pairwise (Disjoint on D) := fun c d hcd => (hDis hcd).mono (hDsub c) (hDsub d)
  have hExact (c : ι) : μ (D c) = a * ν c B := by
    have h := congrArg (fun η : Measure ℝ => η (U c))
      (map_horizontal_horoballStrip 1 (Real.exp u) (Real.exp_pos u))
    rw [Measure.map_apply UpperHalfPlane.continuous_re.measurable (hU c),
      Measure.restrict_apply (UpperHalfPlane.continuous_re.measurable (hU c)),
      Measure.smul_apply,smul_eq_mul,one_div,←Real.exp_neg] at h
    calc
      _ = volume ((Matrix.SpecialLinearGroup.mapGL ℝ (P c)) • S c) :=
        OrbitSurface.area_image Γ (hFrameS c) (hImageInj c)
      _ = a * (volume.restrict (Ico (0:ℝ) 1)) (U c) := by
        rw [measure_smul]
        exact h
      _ = _ := by
        dsimp only [ν,physicalHorocycleArclength]
        rw [Measure.map_apply (continuous_physicalHorocyclePoint Γ (P c) 1 (by norm_num)).measurable hB]
        change _ = a * ((ENNReal.ofReal (1/1) • volume.restrict (Ico (0:ℝ) 1)) (U c))
        rw [Measure.smul_apply,smul_eq_mul,div_one,ENNReal.ofReal_one,one_mul]
  have hTail : {x | u < dist x (T x)} = ⋃ c, C c (Real.exp u) :=
    actual_unit_cusp_displacement_superlevel Γ g P T hFrame hVert hId hRange u hu
  have hPart : {x | u < dist x (T x) ∧ T x ∈ B} = ⋃ c, D c := by
    ext x
    change (x ∈ {y | u < dist y (T y)} ∧ T x ∈ B) ↔ x ∈ ⋃ c, D c
    rw [hTail]
    constructor
    · rintro ⟨hx,hFoot⟩
      obtain ⟨c,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp hx
      have hz₁ : z ∈ horoballStrip 1 1 := ⟨hz.1,hExp.trans_lt hz.2⟩
      have hv := hVert c z hz₁
      rw [hv] at hFoot
      exact mem_iUnion.mpr ⟨c,_,⟨z,⟨hFoot,hz⟩,rfl⟩,rfl⟩
    · intro hx
      obtain ⟨c,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp hx
      refine ⟨mem_iUnion.mpr ⟨c,_,⟨z,hz.2,rfl⟩,rfl⟩,?_⟩
      rw [hVert c z (hSsub c hz)]
      exact hz.1
  rw [hPart,measure_iUnion hDDis hDMeasure,show (fun c => μ (D c)) = (fun c => a * ν c B) from funext hExact,
    ENNReal.tsum_mul_left,hArea,Measure.add_apply,Measure.sum_apply _ hB]
  gcongr
  exact le_add_self

end WP.Geometry.HyperbolicCusps
