import Papers.WP.Proof.Geometry.DirichletCoreHeight
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Signed period reduction, retaining a nonzero negative period. -/
theorem exists_signed_period_reduce (q : ℝ) (hq : q ≠ 0) (x₀ x : ℝ) :
    ∃ n : ℤ, x₀ ≤ x + n * q ∧ x + n * q < x₀ + |q| := by
  by_cases hp : 0 < q
  · refine ⟨-toIcoDiv hp x₀ x, ?_⟩
    have h := sub_toIcoDiv_zsmul_mem_Ico hp x₀ x
    simp only [zsmul_eq_mul] at h
    simpa only [mem_Ico, Int.cast_neg, neg_mul, ← sub_eq_add_neg, abs_of_pos hp] using h
  · have hn : q < 0 := lt_of_le_of_ne (le_of_not_gt hp) hq
    have h := sub_toIcoDiv_zsmul_mem_Ico (neg_pos.mpr hn) x₀ x
    refine ⟨toIcoDiv (neg_pos.mpr hn) x₀ x, ?_⟩
    simpa only [mem_Ico, zsmul_eq_mul, mul_neg, sub_neg_eq_add, abs_of_neg hn] using h

theorem framed_orbit_zpow (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (γ : Γ)
    (q : ℝ) (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (o : ℍ) (a : Γ) (n : ℤ) :
    P⁻¹ • ((γ ^ n * a) • o) = ((n : ℝ) * q) +ᵥ (P⁻¹ • (a • o)) := by
  have h := framed_parabolic_zpow P γ q hform n (P⁻¹ • (a • o))
  simp only [smul_inv_smul] at h
  change P⁻¹ • (((γ ^ n * a : Γ) : SL(2, ℝ)) • o) = _
  rw [Subgroup.coe_mul, Subgroup.coe_zpow, mul_smul]
  change P⁻¹ • ((γ : SL(2, ℝ)) ^ n • (a • o)) = _
  rw [h, inv_smul_smul]

/-- Actual group elements whose original orbit points lie in the closed
one-period frame window and at least half the original center height. -/
def highWindowSites (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (q : ℝ) (o : ℍ) : Set Γ :=
  {a | (P⁻¹ • o).re ≤ (P⁻¹ • (a • o)).re ∧
    (P⁻¹ • (a • o)).re ≤ (P⁻¹ • o).re + |q| ∧
    (P⁻¹ • o).im / 2 ≤ (P⁻¹ • (a • o)).im}

theorem one_mem_highWindowSites (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (q : ℝ) (o : ℍ) :
    (1 : Γ) ∈ highWindowSites Γ P q o := by
  simp only [highWindowSites, mem_ofPred_eq, one_smul]
  exact ⟨le_rfl, le_add_of_nonneg_right (abs_nonneg q), by linarith [(P⁻¹ • o).im_pos]⟩

theorem exists_reduced_highWindowSite (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ))
    (γ : Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (o : ℍ) (a : Γ) (ha : (P⁻¹ • o).im / 2 ≤ (P⁻¹ • (a • o)).im) :
    ∃ n : ℤ, γ ^ n * a ∈ highWindowSites Γ P q o ∧
      (P⁻¹ • ((γ ^ n * a) • o)).im = (P⁻¹ • (a • o)).im := by
  obtain ⟨n, hn⟩ := exists_signed_period_reduce q hq (P⁻¹ • o).re (P⁻¹ • (a • o)).re
  refine ⟨n, ?_, ?_⟩
  · change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
    rw [framed_orbit_zpow Γ P γ q hform o a n]
    simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
    exact ⟨by linarith [hn.1], by linarith [hn.2], ha⟩
  · rw [framed_orbit_zpow Γ P γ q hform o a n, UpperHalfPlane.vadd_im]

/-- True finiteness comes from the original discrete action on a genuine
compact coordinate rectangle; the upper height bound is produced by the core. -/
theorem highWindowSites_finite (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) :
    (highWindowSites Γ P q o).Finite := by
  let Y := |q| / (2 * Real.sinh (1 / 8))
  have hY : 0 < Y := div_pos (abs_pos.mpr hq) (by positivity)
  let box := Icc (P⁻¹ • o).re ((P⁻¹ • o).re + |q|) ×ˢ
    Icc (Real.log ((P⁻¹ • o).im / 2)) (Real.log Y)
  let K := (cuspCoordinates P).symm '' box
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
    (cuspCoordinates P).symm.continuous
  have hf := finite_disjoint_inter_image (Γ := Γ) (K := {o}) (L := K)
    isCompact_singleton hK
  apply hf.subset
  intro a ha
  refine ⟨a • o, ⟨o, by simp, rfl⟩, ?_⟩
  refine ⟨cuspCoordinates P (a • o), ?_, (cuspCoordinates P).symm_apply_apply _⟩
  change _ ∈ Icc _ _ ×ˢ Icc _ _
  refine ⟨⟨ha.1, ha.2.1⟩, ?_⟩
  change Real.log ((P⁻¹ • o).im / 2) ≤ Real.log (P⁻¹ • (a • o)).im ∧
    Real.log (P⁻¹ • (a • o)).im ≤ Real.log Y
  exact ⟨Real.log_le_log (by positivity) ha.2.2,
    Real.log_le_log (P⁻¹ • (a • o)).im_pos
      (core_orbit_frame_height_le Γ o ho γ hγ P q hform a)⟩

end WP.Geometry.HyperbolicDirichlet
