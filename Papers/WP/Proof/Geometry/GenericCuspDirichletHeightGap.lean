import Papers.WP.Proof.Geometry.ActualCuspHighSites

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- An actual positive-depth core point gives a finite signed-period window and a truly
attained global orbit-height maximum with gap; no whole-group finite area is assumed. -/
theorem exists_high_window_gap_at_depth (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (e : ℝ) (he : 0 < e)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ e)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) :
    ∃ F : Finset Γ, (↑F : Set Γ) = highWindowSites Γ P q o ∧ 1 ∈ F ∧
      ∃ M : ℝ, ∃ b ∈ F, (P⁻¹ • (b • o)).im = M ∧ (P⁻¹ • o).im ≤ M ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ M / 2 ∧ ∀ a : Γ,
          (P⁻¹ • (a • o)).im ≤ M ∧
            ((P⁻¹ • (a • o)).im ≠ M → (P⁻¹ • (a • o)).im ≤ M - δ) := by
  classical
  let Y := |q| / (2 * Real.sinh e)
  have hY : 0 < Y := div_pos (abs_pos.mpr hq)
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  have hheight (a : Γ) : (P⁻¹ • (a • o)).im ≤ Y := by
    apply le_of_not_gt
    intro hh
    have hd : a • o ∈ displacementRegion γ e := by
      rw [displacementRegion_horoball P γ q e he hform]
      exact ⟨P⁻¹ • (a • o), hh, smul_inv_smul P (a • o)⟩
    exact ho ⟨a • o, OrbitSurface.projection_smul Γ a o, γ, hγ.1, hγ.2.1, hd⟩
  have hfinite : (highWindowSites Γ P q o).Finite := by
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
      Real.log_le_log (P⁻¹ • (a • o)).im_pos (hheight a)⟩
  let F := hfinite.toFinset
  have hF (a : Γ) : a ∈ F ↔ a ∈ highWindowSites Γ P q o := hfinite.mem_toFinset
  have h1 : (1 : Γ) ∈ F := (hF 1).mpr (one_mem_highWindowSites Γ P q o)
  let S := F.image (fun a : Γ => (P⁻¹ • (a • o)).im)
  have hc : (P⁻¹ • o).im ∈ S := by
    exact Finset.mem_image.mpr ⟨1, h1, by simp⟩
  obtain ⟨M, hMS, hcM, δ, hδpos, hδcap, hmax, hgap⟩ :=
    finite_real_max_gap S (P⁻¹ • o).im hc (P⁻¹ • o).im_pos
  obtain ⟨b, hb, hbM⟩ := Finset.mem_image.mp hMS
  refine ⟨F, hfinite.coe_toFinset, h1, M, b, hb, hbM, hcM, δ, hδpos, hδcap, ?_⟩
  intro a
  by_cases ha : (P⁻¹ • o).im / 2 ≤ (P⁻¹ • (a • o)).im
  · obtain ⟨n, hn, hsame⟩ := exists_reduced_highWindowSite Γ P γ q hq hform o a ha
    have hy : (P⁻¹ • (a • o)).im ∈ S :=
      Finset.mem_image.mpr ⟨γ ^ n * a, (hF _).mpr hn, hsame⟩
    have hle := hmax _ hy
    exact ⟨hle, fun hne => hgap _ hy (lt_of_le_of_ne hle hne)⟩
  · have hlo := lt_of_not_ge ha
    constructor
    · linarith [(P⁻¹ • o).im_pos]
    · intro _
      linarith

end WP.Geometry.HyperbolicDirichlet
