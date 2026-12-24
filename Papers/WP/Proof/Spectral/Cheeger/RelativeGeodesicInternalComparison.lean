import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicM1

/-! The straightening comparison for interfaces already in the physical interior.
For these interfaces the Step 2 area and length losses vanish. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups _root_.Topology
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.External.Classical
open WP.V5.Stage1.FermiCollar

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "H" => nativeInternalInfimum Δ hf F hs hd z hz

private theorem internalComparison_ofReal {u : ℝ} (hu : 0 ≤ u) :
    (1 + (ENNReal.ofReal u)⁻¹)⁻¹ = ENNReal.ofReal (u / (1 + u)) := by
  obtain rfl | hp := hu.eq_or_lt
  · simp
  rw [← ENNReal.ofReal_inv_of_pos hp,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hu),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp
  ring

/-- A smooth internal cut has comparison coefficient
`H / (1 + H)`, with limiting value one if the internal geodesic
infimum is empty. -/
theorem internal_comparison_mul_smallerSideArea_le
    (hstraight : FiniteCutStraightening Δ hf F hs hd z hz)
    {D : Set (Space Γ C)} (hD : SmoothInternalCut Γ C D) :
    (1 + H⁻¹)⁻¹ * ENNReal.ofReal (smallerSideArea Γ C D) ≤ relativeCutLength Γ C D := by
  by_cases hL : relativeCutLength Γ C D = ⊤
  · rw [hL]
    exact le_top
  obtain ⟨E, P, hlength, harea⟩ := hstraight D hD hL
  obtain ⟨G⟩ := finiteCut_nativeGeodesicGraph Δ F z hf hs hd hz E P
  let m := smallerSideArea Γ C D
  let L := (relativeCutLength Γ C D).toReal
  by_cases hm : 0 < m
  · have hthreshold (u : ℝ) (hu : 0 ≤ u) (hH : ENNReal.ofReal u ≤ H) :
        (1 + (ENNReal.ofReal u)⁻¹)⁻¹ ≤
          relativeCutLength Γ C D / ENNReal.ofReal m := by
      have hbound : u * (m - L) ≤ L :=
        (mul_le_mul_of_nonneg_left harea hu).trans
          ((threshold_mul_smallerSideArea_le_geodesic_length Δ hf F hs hd z hz P G hu hH).trans
            hlength)
      have hden : 0 < 1 + u := by positivity
      have hratio : u / (1 + u) ≤ L / m := by
        apply (div_le_div_iff₀ hden hm).mpr
        linarith only [hbound]
      rw [internalComparison_ofReal hu, ← ENNReal.ofReal_toReal hL,
        ← ENNReal.ofReal_div_of_pos hm]
      exact ENNReal.ofReal_le_ofReal hratio
    have hcompare : (1 + H⁻¹)⁻¹ ≤ relativeCutLength Γ C D / ENNReal.ofReal m := by
      by_cases htop : H = ⊤
      · rw [htop]
        have hlim : Tendsto (fun u : ℝ => (1 + (ENNReal.ofReal u)⁻¹)⁻¹)
            atTop (𝓝 ((1 + (⊤ : ℝ≥0∞)⁻¹)⁻¹)) :=
          tendsto_inv_iff.mpr (tendsto_const_nhds.add
            (tendsto_inv_iff.mpr ENNReal.tendsto_ofReal_atTop))
        apply le_of_tendsto hlim
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        exact hthreshold u hu (htop ▸ le_top)
      · simpa only [ENNReal.ofReal_toReal htop] using
          hthreshold (H).toReal ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal htop])
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hm))
      (Or.inl ENNReal.ofReal_ne_top)).mp hcompare
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hm), mul_zero]
    exact bot_le

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem relativeInterior_eq_univ_of_empty_cut (hF : F = ∅) :
    relativeInterior Γ C = univ := by
  have hdomain : C = univ := hF ▸ pieceDomain_empty Δ z
  simp [relativeInterior, hdomain, imageDomain_univ]

/-- On the uncut original surface all relative cuts are internal, so
the same sharper comparison holds for their infimum. -/
theorem uncut_smoothRelativeCheeger_lower
    (hF : F = ∅) (hstraight : FiniteCutStraightening Δ hf F hs hd z hz) :
    (1 + H⁻¹)⁻¹ ≤ smoothRelativeCheeger Γ C := by
  have hInterior := relativeInterior_eq_univ_of_empty_cut Δ F z hF
  apply le_sInf
  rintro _ ⟨D, hD, hm, rfl⟩
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hm))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
      (internal_comparison_mul_smallerSideArea_le Δ hf F hs hd z hz hstraight
        (smoothInternalCut_of_frontier_subset Γ C hD (by rw [hInterior]; exact subset_univ _)))

/-- The comparison on the uncut surface also bounds the original
weak Neumann form through the same relative coarea argument. -/
theorem uncut_neumann_gap_of_internal_geodesic
    (hF : F = ∅) (hstraight : FiniteCutStraightening Δ hf F hs hd z hz)
    (hsard : ScalarPlanarSard) (hlevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz) :
    originalNeumannVarianceGap Γ C (pieceDomain_interior_nonempty Δ F z hz)
      (((1 + H⁻¹)⁻¹) ^ (2 : ℕ) / 4).toReal := by
  have hInterior := relativeInterior_eq_univ_of_empty_cut Δ F z hF
  have hpos : (0 : ℝ≥0∞) < 1 + H⁻¹ :=
    zero_lt_one.trans_le (le_add_of_nonneg_right bot_le)
  exact finiteCut_neumann_cheeger_of_smooth_relative_cuts Δ hf F hs hd z hz hsard hlevels
    (ENNReal.inv_ne_top.mpr hpos.ne') fun D hD =>
      internal_comparison_mul_smallerSideArea_le Δ hf F hs hd z hz hstraight
        (smoothInternalCut_of_frontier_subset Γ C hD (by rw [hInterior]; exact subset_univ _))

end WP.Spectral.RelativeGeodesic
