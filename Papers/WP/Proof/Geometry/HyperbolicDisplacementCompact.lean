import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric Topology

namespace WP.Geometry.HyperbolicCompactCore
open HyperbolicModel Axial Classification CyclicCoordinates

/-- A finite explicit transverse coordinate bound for a genuine hyperbolic
small-displacement point. It is derived from the exact original metric. -/
theorem transverse_bound_of_displacement_le (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (R : ℝ) (z : ℍ) (hz : dist z (A • z) ≤ R) :
    |(coordinates A hA z).1| ≤
      Real.sqrt (Real.cosh R / (Real.cosh (translationLength A) - 1)) := by
  have hL := translationLength_pos A hA
  have hcpos : 0 < Real.cosh (translationLength A) - 1 :=
    sub_pos.mpr (Real.one_lt_cosh.mpr hL.ne')
  have hR : 0 ≤ R := dist_nonneg.trans hz
  have hd : Real.cosh (dist z (A • z)) ≤ Real.cosh R := by
    apply Real.cosh_le_cosh.mpr
    simpa only [abs_of_nonneg dist_nonneg,abs_of_nonneg hR] using hz
  rw [cosh_hyperbolic_displacement A hA] at hd
  have hsq : (coordinates A hA z).1 ^ 2 ≤
      Real.cosh R / (Real.cosh (translationLength A) - 1) := by
    apply (le_div_iff₀ hcpos).mpr
    nlinarith only [hd,Real.cosh_pos (translationLength A)]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (div_nonneg (Real.cosh_pos R).le hcpos.le)]
  exact hsq

theorem hyperbolic_zpow_displacement (A : SL(2, ℝ)) (n : ℤ) (z : ℍ) :
    dist (A ^ n • z) (A • (A ^ n • z)) = dist z (A • z) := by
  have he : A • (A ^ n • z) = A ^ n • (A • z) := by
    rw [← mul_smul,← mul_smul,((Commute.refl A).zpow_right n).eq]
  rw [he,(isometry_smul ℍ (A ^ n)).dist_eq]

/-- The projected closed displacement sublevel of any actual hyperbolic
matrix is compact in the actual ambient orbit quotient. No discreteness,
freeness, finite area, or compact ambient surface is needed for this fact. -/
theorem isCompact_projected_hyperbolic_displacement (Γ : Subgroup SL(2, ℝ))
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (R : ℝ) :
    IsCompact (OrbitSurface.projection Γ '' {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) ≤ R}) := by
  let L := translationLength (γ : SL(2, ℝ))
  have hL : 0 < L := translationLength_pos γ hγ
  let B := Real.sqrt (Real.cosh R / (Real.cosh L - 1))
  let S : Set ℍ := {z | dist z ((γ : SL(2, ℝ)) • z) ≤ R}
  let K : Set ℍ := (coordinates γ hγ).symm '' (Icc (-B) B ×ˢ Icc 0 L)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (coordinates γ hγ).symm.continuous
  have hS : IsClosed S := isClosed_le
    (continuous_id.dist (continuous_const_smul (γ : SL(2, ℝ)))) continuous_const
  have himage : OrbitSurface.projection Γ '' S = OrbitSurface.projection Γ '' (K ∩ S) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      let n : ℤ := -toIcoDiv hL 0 (coordinates γ hγ z).2
      let w : ℍ := (γ : SL(2, ℝ)) ^ n • z
      have hwS : w ∈ S := by
        change dist ((γ : SL(2, ℝ)) ^ n • z)
          ((γ : SL(2, ℝ)) • ((γ : SL(2, ℝ)) ^ n • z)) ≤ R
        rw [hyperbolic_zpow_displacement]
        exact hz
      have hcoord := coordinates_zpow γ hγ n z
      have hx : (coordinates γ hγ w).1 ∈ Icc (-B) B := by
        apply abs_le.mp
        exact transverse_bound_of_displacement_le γ hγ R w hwS
      have hv : (coordinates γ hγ w).2 ∈ Icc 0 L := by
        have hmod := toIcoMod_mem_Ico hL 0 (coordinates γ hγ z).2
        have hy : (coordinates γ hγ w).2 ∈ Ico 0 L := by
          change (coordinates γ hγ ((γ : SL(2, ℝ)) ^ n • z)).2 ∈ Ico 0 L
          rw [hcoord]
          simpa [n,L,toIcoMod,zsmul_eq_mul,sub_eq_add_neg] using hmod
        exact ⟨hy.1,hy.2.le⟩
      refine ⟨w,⟨?_,hwS⟩,?_⟩
      · exact ⟨coordinates γ hγ w,⟨hx,hv⟩,(coordinates γ hγ).symm_apply_apply w⟩
      · change OrbitSurface.projection Γ ((γ ^ n : Γ) • z) = _
        exact OrbitSurface.projection_smul Γ (γ ^ n) z
    · exact Set.image_mono Set.inter_subset_right
  rw [himage]
  exact (hK.inter_right hS).image (OrbitSurface.continuous_projection Γ)

end WP.Geometry.HyperbolicCompactCore
