import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCuspUnitFrame
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldGroupDepth
import Papers.WP.Proof.Geometry.ActualCuspDisk.PhysicalExcision

/-! The finite-area proof's physical old neck move also applies to any
complete original surface, including a native BC infinite seed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.PlanarCutoffs WP.V5.Spectral.ModifiedArea
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The exact closed old tail corresponding to the actual cusp class has
the horizontal seam at its normalized height. -/
theorem projection_mem_group_cusp_closed_of_unit_height (c : ParabolicCuspClass Γ)
    (e : ℝ) (he : 0 < e) (z : ℍ)
    (hz : uniformHeight e ≤ ((classUnitFrame Γ c)⁻¹ • z).im) :
    OrbitSurface.projection Γ z ∈ closure (cuspClassRegionAt Γ e c) := by
  have hClosed : closure (cuspRegion Γ e (cuspClassPrimitive Γ c).val) =
      WP.Geometry.HyperbolicCompactCore.closedDisplacementImage Γ (cuspClassPrimitive Γ c).val (2*e) :=
    closure_cuspRegion Γ (cuspClassPrimitive Γ c).val (cuspClassFrame Γ c)
      (cuspClassShift Γ c) (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e he
  rw [cuspClassRegionAt_representative,hClosed]
  exact ⟨z,(classUnitFrame_closed_displacement_iff Γ c z e he).mpr hz,rfl⟩

/-- At the original opening horocycle, this actual point lies outside the
interiors of all caps, including its own. -/
theorem outside_group_cap_interiors_of_unit_height_eq (c : ParabolicCuspClass Γ)
    (z : ℍ) (hz : ((classUnitFrame Γ c)⁻¹ • z).im = uniformHeight normInnerCut) :
    ∀ d, oldPoint Γ (OrbitSurface.projection Γ z) ∉ groupFilledCapInterior Γ d := by
  let x := OrbitSurface.projection Γ z
  have hIn := projection_mem_group_cusp_closed_of_unit_height Γ c normInnerCut normInnerCut_pos z hz.ge
  have hquarter : normInnerCut < (1/4 : ℝ) := normInnerCut_le_outer.trans_lt (by norm_num)
  have hQ := closure_cuspClassRegionAt_subset_quarter Γ normInnerCut normInnerCut_pos hquarter c hIn
  have hMem : z ∈ displacementRegion (cuspClassPrimitive Γ c).val (1/4) := by
    apply (classUnitFrame_displacement_iff Γ c z (1/4) (by norm_num)).mpr
    rw [hz,uniformHeight,uniformHeight]
    apply one_div_lt_one_div_of_lt
    · positivity [Real.sinh_pos_iff.mpr normInnerCut_pos]
    · exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hquarter) (by norm_num)
  have hHeight := groupCuspHeight_frame Γ c z hMem hQ
  rw [← classUnitFrame_height Γ c z,hz] at hHeight
  intro d hd
  have hD := (oldPoint_mem_groupFilledCapInterior Γ d x).mp hd
  rcases eq_or_ne c d with rfl | hcd
  · have hStrict := (groupCuspHeight_gt_iff Γ c hQ normInnerCut_pos hquarter.le).mpr hD
    rw [hHeight] at hStrict
    exact (lt_irrefl _) hStrict
  · exact disjoint_left.mp (cuspClassClosedTails_pairwiseDisjoint Γ normInnerCut normInnerCut_pos
      hquarter hcd) hIn (subset_closure hD)

/-- For every chosen translated lift of an old shallow root, its actual
normalized height is bounded by the physical cutoff at depth `τ`. -/
theorem group_unit_frame_root_height_le (c : ParabolicCuspClass Γ)
    (g : Γ) (o : ℍ) (τ : ℝ) (ho : OrbitSurface.projection Γ o ∈ groupRootDepthCore Γ τ) :
    ((((g : SL(2,ℝ)) * classUnitFrame Γ c)⁻¹) • o).im ≤
      uniformHeight normInnerCut * Real.exp τ := by
  rw [← root_depth_height]
  apply le_of_not_gt
  intro h
  have hMem : (g : SL(2,ℝ))⁻¹ • o ∈
      displacementRegion (cuspClassPrimitive Γ c).val (rootDepthParameter τ) :=
    (classUnitFrame_displacement_iff Γ c _ _ (root_depth_parameter_pos τ)).mpr
      (by simpa only [mul_inv_rev,mul_smul] using h)
  apply ho
  apply mem_iUnion.mpr
  refine ⟨c,?_⟩
  rw [cuspClassRegionAt_representative]
  exact ⟨_,hMem,OrbitSurface.projection_smul Γ g⁻¹ o⟩

/-- An original old root below the fixed depth has a point of the
original core within old distance `τ`. The two points belong to the same
closed cap if movement was needed. -/
theorem group_shallow_old_root_has_core_point (p : OrbitSurface Γ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hp : p ∈ groupRootDepthCore Γ τ) :
    ∃ q : OrbitSurface Γ,
      (∀ c, oldPoint Γ q ∉ groupFilledCapInterior Γ c) ∧
      dist p q ≤ τ ∧ (q = p ∨ ∃ c,
        p ∈ closure (cuspClassRegionAt Γ normInnerCut c) ∧
        q ∈ closure (cuspClassRegionAt Γ normInnerCut c)) := by
  by_cases hCap : ∃ c, p ∈ cuspClassRegionAt Γ normInnerCut c
  · obtain ⟨c,hc⟩ := hCap
    have hClosed := subset_closure hc
    rw [cuspClassRegionAt_representative] at hc
    obtain ⟨z,hz,rfl⟩ := hc
    let P := classUnitFrame Γ c
    let Y := uniformHeight normInnerCut
    have hY : 0 < Y := uniform_height_pos _ normInnerCut_pos
    let w : ℍ := P⁻¹ • z
    let u : ℍ := Cusps.upperPoint w.re ⟨Y,hY⟩
    let z₀ := P • u
    have huIm : u.im = Y := by simp [u,Cusps.upperPoint]
    have huRe : u.re = w.re := by simp [u,Cusps.upperPoint]
    have hz₀ : (P⁻¹ • z₀).im = Y := by rw [show P⁻¹ • z₀ = u from inv_smul_smul P u,huIm]
    have hw : Y < w.im := (classUnitFrame_displacement_iff Γ c z normInnerCut normInnerCut_pos).mp hz
    have hUp : w.im ≤ Y * Real.exp τ := by
      simpa only [P,w,Y,Subgroup.coe_one,one_mul] using group_unit_frame_root_height_le Γ c 1 z τ hp
    refine ⟨OrbitSurface.projection Γ z₀,
      outside_group_cap_interiors_of_unit_height_eq Γ c z₀ hz₀,?_,Or.inr ⟨c,hClosed,
        projection_mem_group_cusp_closed_of_unit_height Γ c normInnerCut normInnerCut_pos z₀ hz₀.ge⟩⟩
    apply (OrbitSurface.dist_projection_le Γ z z₀).trans
    change dist z (P • u) ≤ τ
    rw [← show P • w = z from smul_inv_smul P z, (isometry_smul ℍ P).dist_eq,
      UpperHalfPlane.dist_of_re_eq huRe.symm,Real.dist_eq,huIm]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hY hw.le))]
    have hLog := Real.log_le_log w.im_pos hUp
    rw [Real.log_mul hY.ne' (Real.exp_pos τ).ne',Real.log_exp] at hLog
    linarith
  · refine ⟨p,?_,by simpa only [dist_self] using hτ,Or.inl rfl⟩
    intro c hc
    exact hCap ⟨c,(oldPoint_mem_groupFilledCapInterior Γ c p).mp hc⟩

/-- The original stock chart can be read in a genuine deck translate
at each chosen old lift of one of its old points. -/
theorem group_unit_frame_of_old_stock_point (c : ParabolicCuspClass Γ) (z : ℍ)
    (hz : oldPoint Γ (OrbitSurface.projection Γ z) ∈ (centerFilledChart Γ c).source) :
    ∃ g : Γ, uniformHeight fillCut <
      ((((g : SL(2,ℝ)) * classUnitFrame Γ c)⁻¹) • z).im := by
  have h := (oldPoint_mem_center_source_iff Γ c _).mp hz
  rw [range_classDiskMap,cuspClassRegionAt_representative] at h
  obtain ⟨w,hw,hProj⟩ := h
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp hProj
  have hg' : ((g : SL(2,ℝ))⁻¹ • z : ℍ) = w := by
    rw [← hg]
    exact inv_smul_smul (g : SL(2,ℝ)) w
  refine ⟨g,?_⟩
  rw [mul_inv_rev,mul_smul,hg']
  exact (classUnitFrame_displacement_iff Γ c w fillCut fillCut_pos).mp hw

/-- All points shared by the retained open old window and a stock chart
are read in its exact normalized logarithmic height band. -/
theorem group_stock_point_in_old_height_band (o : ℍ) {τ W η : ℝ}
    (ho : OrbitSurface.projection Γ o ∈ groupRootDepthCore Γ τ)
    (hDeep : τ+W ≤ η)
    (hOuter : Real.log (uniformHeight normInnerCut) - Real.log (uniformHeight fillCut) ≤ η)
    (c : ParabolicCuspClass Γ) (q : OrbitSurface Γ)
    (hq : q ∈ ball (OrbitSurface.projection Γ o) W)
    (hStock : oldPoint Γ q ∈ (centerFilledChart Γ c).source) :
    ∃ (y : {y : ℝ // 0 < y}) (θ : ℝ),
      OrbitSurface.projection Γ (classUnitFrame Γ c • Cusps.upperPoint θ y) = q ∧
        uniformHeight fillCut < y.val ∧
        |Real.log y.val - Real.log (uniformHeight normInnerCut)| ≤ η := by
  rw [← OrbitSurface.image_ball_projection] at hq
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨g,hg⟩ := group_unit_frame_of_old_stock_point Γ c z hStock
  let P := (g : SL(2,ℝ)) * classUnitFrame Γ c
  let w : ℍ := P⁻¹ • z
  let y : {y : ℝ // 0 < y} := ⟨w.im,w.im_pos⟩
  have hw : Cusps.upperPoint w.re y = w := by
    apply UpperHalfPlane.ext_re_im
    · simp [Cusps.upperPoint]
    · simp [Cusps.upperPoint,y]
  refine ⟨y,w.re,?_ ,hg,?_⟩
  · rw [hw,← OrbitSurface.projection_smul Γ g (classUnitFrame Γ c • w)]
    change OrbitSurface.projection Γ ((g : SL(2,ℝ)) • (classUnitFrame Γ c • w)) = _
    rw [← mul_smul]
    change OrbitSurface.projection Γ (P • w) = _
    rw [smul_inv_smul]
  · have hRoot := group_unit_frame_root_height_le Γ c g o τ ho
    change (P⁻¹ • o).im ≤ uniformHeight normInnerCut * Real.exp τ at hRoot
    have hL := Real.log_le_log (P⁻¹ • o).im_pos hRoot
    rw [Real.log_mul (uniform_height_pos normInnerCut normInnerCut_pos).ne'
      (Real.exp_pos τ).ne',Real.log_exp] at hL
    have hMoved := (UpperHalfPlane.dist_log_im_le w (P⁻¹ • o)).trans
      (by simpa only [w,(isometry_smul ℍ P⁻¹).dist_eq] using (mem_ball.mp hz).le)
    rw [Real.dist_eq] at hMoved
    have hHigh := (abs_le.mp hMoved).2
    have hLow := (Real.log_lt_log (uniform_height_pos _ fillCut_pos) hg).le
    change |Real.log w.im - Real.log (uniformHeight normInnerCut)| ≤ η
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end WP.V5.Spectral.ActualFilledNormal
