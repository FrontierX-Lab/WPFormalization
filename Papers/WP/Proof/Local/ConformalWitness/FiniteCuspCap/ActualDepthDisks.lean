import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.UnitDisks

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

theorem cuspDiskRadius_strictMono {d e : ℝ} (hd : 0 < d) (hde : d < e) :
    cuspDiskRadius d < cuspDiskRadius e := by
  apply Real.exp_lt_exp.mpr
  have hsd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd
  have hs : Real.sinh d < Real.sinh e := Real.sinh_strictMono hde
  simpa only [neg_div] using neg_lt_neg (div_lt_div_of_pos_left Real.pi_pos hsd hs)

/-- CLOSED q-coordinate threshold is the original CLOSED hyperbolic displacement cut. -/
theorem norm_upstairsCuspQ_le_radius_iff (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (d : ℝ) (hd : 0 < d) (z : ℍ) :
    ‖upstairsCuspQ P q z‖ ≤ cuspDiskRadius d ↔ dist z (A • z) ≤ 2 * d := by
  have hY : 0 < |q| / (2 * Real.sinh d) :=
    div_pos (abs_pos.mpr hq) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hd))
  have hr : -2 * Real.pi * (|q| / (2 * Real.sinh d)) / |q| =
      -Real.pi / Real.sinh d := by
    have hs : Real.sinh d ≠ 0 := (Real.sinh_pos_iff.mpr hd).ne'
    have hq' : |q| ≠ 0 := abs_ne_zero.mpr hq
    field_simp
  rw [parabolic_closed_displacement_coordinate_height P A q hform hq d hd]
  change _ ↔ Real.log (|q| / (2 * Real.sinh d)) ≤ Real.log (P⁻¹ • z).im
  rw [Real.log_le_log_iff hY (P⁻¹ • z).im_pos]
  change ‖Function.Periodic.qParam |q| (P⁻¹ • z : ℍ)‖ ≤ _ ↔ _
  rw [Function.Periodic.norm_qParam, cuspDiskRadius, ← hr, Real.exp_le_exp,
    div_le_div_iff_of_pos_right (abs_pos.mpr hq)]
  change -2 * Real.pi * (P⁻¹ • z).im ≤ -2 * Real.pi * (|q| / (2 * Real.sinh d)) ↔ _
  exact mul_le_mul_left_of_neg (by nlinarith [Real.pi_pos])

/-- The closed radial image at rho(d) is EXACTLY the original whole closed
cusp region at depth d, on the same quotient and same parabolic generator. -/
theorem radialTail_eq_closed_cusp (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (d : ℝ) (hd : 0 < d) (hdfill : d < fillCut) :
    radialTail Γ γ P q hform hq fillCut fillCut_pos (cuspDiskRadius d) =
      closure (cuspRegion Γ d γ) := by
  rw [show closure (cuspRegion Γ d γ) = closedDisplacementImage Γ γ (2 * d) from
    closure_cuspRegion Γ γ P q hform hq d hd]
  let D := cyclicCuspDiskHomeomorph P γ q hform hq fillCut fillCut_pos
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    let u := (D.symm w).val
    obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers (γ : SL(2, ℝ))) u
    have hwz : upstairsCuspQ P q z = w.val := by
      have hh : (parabolicDiskHomeomorph P γ q hform hq u).val = w.val := by
        change (D (D.symm w)).val = w.val
        rw [D.apply_symm_apply]
      rw [← hz, parabolicDiskHomeomorph_projection] at hh
      exact hh
    refine ⟨z, (norm_upstairsCuspQ_le_radius_iff P γ q hform hq d hd z).mp ?_, ?_⟩
    · rw [hwz]
      exact hw
    · change OrbitSurface.projection Γ z = cuspInclusion Γ γ u
      change cuspInclusion Γ γ (OrbitSurface.projection _ z) = cuspInclusion Γ γ u
      rw [hz]
  · rintro ⟨z, hz, rfl⟩
    change dist z ((γ : SL(2, ℝ)) • z) ≤ 2 * d at hz
    have hfill : OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) z ∈
        cyclicCusp γ fillCut := by
      rw [projection_mem_cyclicCusp]
      change dist z ((γ : SL(2, ℝ)) • z) < 2 * fillCut
      linarith
    let w := D ⟨OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) z, hfill⟩
    refine ⟨w, ?_, ?_⟩
    · change ‖upstairsCuspQ P q z‖ ≤ cuspDiskRadius d
      exact (norm_upstairsCuspQ_le_radius_iff P γ q hform hq d hd z).mpr hz
    · change cuspInclusion Γ γ ((D.symm (D ⟨_, hfill⟩)).val) = _
      rw [D.symm_apply_apply]
      rfl

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual disk caps the whole original depth-d cusp, including its
real neck. This is the needed gluing identification with actual truncations. -/
theorem range_closedCenterDisk_at_depth (c : ParabolicCuspClass Γ) (d : ℝ)
    (hd : 0 < d) (hdfill : d < fillCut) :
    Set.range (closedCenterDisk Γ c (cuspDiskRadius d) (cuspDiskRadius_strictMono hd hdfill)) =
      oldPoint Γ '' closure (cuspClassRegionAt Γ d c) ∪ {newPoint Γ c} := by
  rw [range_closedCenterDisk Γ c (cuspDiskRadius d) (cuspDiskRadius_pos d).le]
  change oldPoint Γ '' radialTail Γ (cuspClassPrimitive Γ c).val (cuspClassFrame Γ c)
    (cuspClassShift Γ c) (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c)
    fillCut fillCut_pos (cuspDiskRadius d) ∪ {newPoint Γ c} = _
  rw [radialTail_eq_closed_cusp Γ _ _ _ _ _ d hd hdfill,
    cuspClassRegionAt_representative]

/-- The same standard unit disk caps the ORIGINAL whole closed cusp at d. -/
theorem range_unitClosedCenterDisk_at_depth (c : ParabolicCuspClass Γ) (d : ℝ)
    (hd : 0 < d) (hdfill : d < fillCut) :
    Set.range (unitClosedCenterDisk Γ c (cuspDiskRadius d) (cuspDiskRadius_pos d)
      (cuspDiskRadius_strictMono hd hdfill)) =
      oldPoint Γ '' closure (cuspClassRegionAt Γ d c) ∪ {newPoint Γ c} := by
  rw [range_unitClosedCenterDisk Γ c (cuspDiskRadius d) (cuspDiskRadius_pos d)]
  rw [← range_closedCenterDisk Γ c (cuspDiskRadius d) (cuspDiskRadius_pos d).le
    (cuspDiskRadius_strictMono hd hdfill)]
  exact range_closedCenterDisk_at_depth Γ c d hd hdfill

/-- WHOLE finite gluing at the ORIGINAL depth d, including every neck and
all added centers, with the actual compact truncation kept fixed. -/
theorem filledCompletion_eq_actual_closed_tails (K : Set (OrbitSurface Γ))
    (F : Finset (ParabolicCuspClass Γ)) (d : ℝ) (hd : 0 < d) (hdfill : d < fillCut) :
    filledCompletion Γ K F (cuspDiskRadius d) (cuspDiskRadius_strictMono hd hdfill) =
      oldPoint Γ '' K ∪ ⋃ c ∈ F,
        (oldPoint Γ '' closure (cuspClassRegionAt Γ d c) ∪ {newPoint Γ c}) := by
  apply congrArg (fun S : Set (FilledPoint Γ) => oldPoint Γ '' K ∪ S)
  apply Set.iUnion_congr
  intro c
  apply Set.iUnion_congr
  intro _hc
  exact range_closedCenterDisk_at_depth Γ c d hd hdfill

end WP.V5.Local.ConformalWitness.FiniteCuspCap
