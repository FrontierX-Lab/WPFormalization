import Papers.WP.Proof.Geometry.HoroballStripArea
import Papers.WP.Proof.Geometry.ActualParabolicCusp

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification

theorem exists_integer_horizontal_reduce (q x : ℝ) (hq : q ≠ 0) :
    ∃ n : ℤ, x + n * q ∈ Ico 0 |q| := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (abs_pos.mpr hq) x 0
  simp only [zero_add, zsmul_eq_mul] at hn
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · refine ⟨n,?_⟩
    simpa only [abs_of_neg hneg, mul_neg, sub_neg_eq_add] using hn
  · refine ⟨-n,?_⟩
    simpa only [abs_of_pos hpos, Int.cast_neg, neg_mul, ← sub_eq_add_neg] using hn

theorem integer_horizontal_reduce_unique (q x : ℝ) (hq : q ≠ 0) (n : ℤ)
    (hx : x ∈ Ico 0 |q|) (hy : x + n * q ∈ Ico 0 |q|) : n = 0 := by
  have hn : |(n : ℝ) * q| < |q| := abs_lt.mpr ⟨by linarith [hx.2,hy.1],
    by linarith [hx.1,hy.2]⟩
  rw [abs_mul] at hn
  have hsmall : |(n : ℝ)| < 1 := by
    apply (mul_lt_mul_iff_left₀ (abs_pos.mpr hq)).mp
    simpa using hn
  have hi : |n| < 1 := by exact_mod_cast hsmall
  have hi' := abs_lt.mp hi
  omega

theorem framed_parabolic_zpow (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (n : ℤ) (z : ℍ) : A ^ n • (P • z) = P • (((n : ℝ) * q) +ᵥ z) := by
  apply (cuspCoordinates P).injective
  rw [cuspCoordinates_zpow P A q hform]
  simp [cuspCoordinates, horizontalCoordinates, add_comm]

/-- The literal half-open period strip in the constructed real frame. -/
def cuspPeriodStrip (P : SL(2, ℝ)) (q e : ℝ) : Set ℍ :=
  (fun z : ℍ => P • z) '' horoballStrip |q| (|q| / (2 * Real.sinh e))

theorem cuspPeriodStrip_subset (P A : SL(2, ℝ)) (q e : ℝ) (he : 0 < e)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) :
    cuspPeriodStrip P q e ⊆ displacementRegion A e := by
  rw [displacementRegion_horoball P A q e he hform]
  exact Set.image_mono (fun _ hz => hz.2)

theorem projection_image_cuspPeriodStrip (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (q e : ℝ) (hq : q ≠ 0) (he : 0 < e)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) :
    OrbitSurface.projection Γ '' cuspPeriodStrip P q e =
      OrbitSurface.projection Γ '' displacementRegion γ e := by
  apply Set.Subset.antisymm
  · exact Set.image_mono (cuspPeriodStrip_subset P γ q e he hform)
  · rintro _ ⟨z,hz,rfl⟩
    rw [displacementRegion_horoball P γ q e he hform] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    obtain ⟨n,hn⟩ := exists_integer_horizontal_reduce q w.re hq
    refine ⟨(γ : SL(2, ℝ)) ^ n • (P • w), ?_, ?_⟩
    · rw [framed_parabolic_zpow P γ q hform]
      refine ⟨((n : ℝ) * q) +ᵥ w,?_,rfl⟩
      exact ⟨by simpa only [UpperHalfPlane.vadd_re,add_comm] using hn,
        by simpa only [horoball, mem_ofPred_eq, UpperHalfPlane.vadd_im] using hw⟩
    · change OrbitSurface.projection Γ ((γ ^ n : Γ) • (P • w)) = _
      exact OrbitSurface.projection_smul Γ (γ ^ n) (P • w)

/-- The actual primitive parabolic period strip is injective under the
original quotient projection. The half-open interval handles the seam exactly. -/
theorem projection_injOn_cuspPeriodStrip (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ)
    (P : SL(2, ℝ)) (q e : ℝ) (hq : q ≠ 0) (he : 0 < e) (hesmall : e ≤ 1 / 4)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) :
    Set.InjOn (OrbitSurface.projection Γ) (cuspPeriodStrip P q e) := by
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ heq
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ (P • z) (P • w)).mp heq
  have hzreg := cuspPeriodStrip_subset P γ q e he hform ⟨z,hz,rfl⟩
  have hwreg := cuspPeriodStrip_subset P γ q e he hform ⟨w,hw,rfl⟩
  obtain ⟨n,hn⟩ := parabolic_identification_is_power Γ γ hγne ht hprim e hesmall a
    (P • z) hzreg (by change a • (P • z) ∈ _; rwa [ha])
  change (a : SL(2, ℝ)) • (P • z) = P • w at ha
  rw [hn, Subgroup.coe_zpow, framed_parabolic_zpow P γ q hform] at ha
  have hzw : ((n : ℝ) * q) +ᵥ z = w := (isometry_smul ℍ P).injective ha
  have hr := congrArg UpperHalfPlane.re hzw
  simp only [UpperHalfPlane.vadd_re] at hr
  have hzero : n = 0 := integer_horizontal_reduce_unique q z.re hq n hz.1
    (by simpa only [add_comm,hr] using hw.1)
  rw [hzero] at hzw
  simp only [Int.cast_zero,zero_mul,zero_vadd] at hzw
  exact congrArg (fun u : ℍ => P • u) hzw

end WP.Geometry.HyperbolicCusps
