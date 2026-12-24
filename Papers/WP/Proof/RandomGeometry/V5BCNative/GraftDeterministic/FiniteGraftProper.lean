import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.ClippedHorocycleHeight
import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates

/-! The original finite graft chain metric is proper. Actual corner heights
clip each ideal triangle to a genuine compact subset on every bounded ball. -/
noncomputable section
open Set Metric
open scoped ENNReal UpperHalfPlane
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot DecorationPath CyclicReroot StarPrefixCarrier WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

private theorem cornerHeight_positive (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (i : Fin 3) (z : ℍ) :
    0 < graftCornerInverseHeight g v i z := by
  have hL := graftLambdas_positive g hP hC v
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  unfold graftCornerInverseHeight
  apply div_pos _ (UpperHalfPlane.im_pos _)
  fin_cases i <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity

private theorem height_bound_corner (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (B C : ℝ)
    (v : GraftVertex g) (i : Fin 3) (z : ℍ) (hz : graftClippedHeight g B v z ≤ C) :
    Real.exp (-C-B) ≤ graftCornerInverseHeight g v i z := by
  have hi : clippedCornerHeight g B v i z ≤ graftClippedHeight g B v z := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have h := (le_max_right (0:ℝ) (graftCornerHeight g v i z-B)).trans (hi.trans hz)
  have hLog : -C-B ≤ Real.log (graftCornerInverseHeight g v i z) := by
    unfold graftCornerHeight at h
    linarith only [h]
  exact (Real.exp_le_exp.mpr hLog).trans_eq (Real.exp_log (cornerHeight_positive g hP hC v i z))

private theorem raw_corner_bounds_rectangle (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (B C : ℝ) (v : GraftVertex g) (z : Triangle)
    (hz : graftClippedHeight g B v z.val ≤ C) :
    let d := horocycleData (graftLambdas g v)
    let m := Real.exp (-C-B)
    z.val.re ∈ Icc (0:ℝ) 1 ∧ z.val.im ∈ Icc (min (m*d.1/3) (m*d.2.1/3)) (d.2.2/m) := by
  intro d m
  let L := graftLambdas g v
  have hL := graftLambdas_positive g hP hC v
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have hD0 : 0 < d.1 := by dsimp only [d,horocycleData]; positivity
  have hD1 : 0 < d.2.1 := by dsimp only [d,horocycleData]; positivity
  have hm : 0 < m := Real.exp_pos _
  have hZ := (triangleRegion_iff z.val).mp z.property
  obtain ⟨hx0,hx1,hCirc⟩ := hZ
  rw [Complex.normSq_apply,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im] at hCirc
  have hR := cubicOriginHeight_model_ratios L hL z.val
  have hB (i : Fin 3) : m ≤ graftCornerInverseHeight g v i z.val :=
    height_bound_corner g hP hC B C v i z.val hz
  have hB₂ := hB 2
  change m ≤ cubicOriginHeight L 2 / ((cubicOriginFrame 2)⁻¹ • z.val).im at hB₂
  rw [hR.2.2] at hB₂
  have hUpper : z.val.im ≤ d.2.2/m := by
    have hh := (le_div_iff₀ z.val.im_pos).mp hB₂
    apply (le_div_iff₀ hm).mpr
    simpa only [mul_comm] using hh
  refine ⟨⟨hx0,hx1⟩,⟨?_,hUpper⟩⟩
  rcases le_total z.val.re (1/2:ℝ) with h | h
  · have hP := mul_nonneg hx0 (sub_nonneg.mpr h)
    have hX : z.val.re ≤ 2*z.val.im^2 := by nlinarith only [hP,hCirc]
    have hXSq : z.val.re^2 ≤ z.val.re := by
      nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hB₀ := hB 0
    change m ≤ cubicOriginHeight L 0 / ((cubicOriginFrame 0)⁻¹ • z.val).im at hB₀
    rw [hR.1] at hB₀
    have hQ := (le_div_iff₀ (mul_pos hD0 z.val.im_pos)).mp hB₀
    have hMul : (m*d.1/3) * z.val.im ≤ z.val.im * z.val.im := by
      nlinarith only [hX,hXSq,hQ]
    exact (min_le_left _ _).trans ((mul_le_mul_iff_of_pos_right z.val.im_pos).mp hMul)
  · have hx' : 0 ≤ 1-z.val.re := sub_nonneg.mpr hx1
    have hP := mul_nonneg hx' (sub_nonneg.mpr h)
    have hX : 1-z.val.re ≤ 2*z.val.im^2 := by nlinarith only [hP,hCirc]
    have hXSq : (z.val.re-1)^2 ≤ 1-z.val.re := by
      nlinarith only [mul_nonneg hx' hx0]
    have hB₁ := hB 1
    change m ≤ cubicOriginHeight L 1 / ((cubicOriginFrame 1)⁻¹ • z.val).im at hB₁
    rw [hR.2.1] at hB₁
    have hQ := (le_div_iff₀ (mul_pos hD1 z.val.im_pos)).mp hB₁
    have hMul : (m*d.2.1/3) * z.val.im ≤ z.val.im * z.val.im := by
      nlinarith only [hX,hXSq,hQ]
    exact (min_le_right _ _).trans ((mul_le_mul_iff_of_pos_right z.val.im_pos).mp hMul)

/-- An upper bound on the actual clipped corner height yields a compact
sublevel set of the original closed hyperbolic triangle. -/
theorem isCompact_graftClippedHeight_sublevel (g : GraftedData)
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (B C : ℝ) (v : GraftVertex g) :
    IsCompact {z : Triangle | graftClippedHeight g B v z.val ≤ C} := by
  let d := horocycleData (graftLambdas g v)
  let m := Real.exp (-C-B)
  let a := min (m*d.1/3) (m*d.2.1/3)
  let b := d.2.2/m
  have hL := graftLambdas_positive g hP hC v
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have ha : 0 < a := by dsimp [a,d,horocycleData]; positivity
  have hb : 0 < b := by dsimp [b,d,horocycleData]; positivity
  let R := horizontalCoordinates.symm '' (Icc (0:ℝ) 1 ×ˢ Icc (Real.log a) (Real.log b))
  have hR : IsCompact R := (isCompact_Icc.prod isCompact_Icc).image horizontalCoordinates.symm.continuous
  have hClosed : IsClosed triangleRegion := isClosed_closedSemiIdealTriangle _ _ _ _
  have hK := hClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hR
  apply hK.of_isClosed_subset
  · exact isClosed_le
      (((graftClippedHeight_lipschitz_piece g hP hC B v).continuous).comp continuous_subtype_val)
      continuous_const
  · intro z hz
    obtain ⟨hx,hy⟩ := raw_corner_bounds_rectangle g hP hC B C v z hz
    refine ⟨horizontalCoordinates z.val,⟨hx,?_⟩,horizontalCoordinates.symm_apply_apply _⟩
    change Real.log z.val.im ∈ Icc (Real.log a) (Real.log b)
    exact ⟨Real.log_le_log ha hy.1,Real.log_le_log z.val.im_pos hy.2⟩

/-- Properness of the original chain metric on a finite real graft,
obtained directly from its original paired horocycle coordinates. -/
theorem graftFinite_proper (g : GraftedData) [Finite (GraftVertex g)]
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (G : GraftMetricRegularity g) : ProperSpace (GraftedSurface g G) := by
  obtain ⟨B,hB⟩ := exists_graftClippedHeight_chain_bound g hP hC
  constructor
  intro x r
  let : PseudoMetricSpace (GraftRawPoint g) := graftPremetric g G
  obtain ⟨⟨v,q⟩,rfl⟩ := SeparationQuotient.surjective_mk x
  let C := graftClippedHeight g B v q.val+r
  let K := ⋃ w : GraftVertex g, graftPiece g G w '' {z : Triangle |
    graftClippedHeight g B w z.val ≤ C}
  have hK : IsCompact K := isCompact_iUnion (fun w =>
    (isCompact_graftClippedHeight_sublevel g hP hC B C w).image
      (piece_lipschitz g G w).continuous)
  apply hK.of_isClosed_subset isClosed_closedBall
  intro y hy
  obtain ⟨⟨w,z⟩,rfl⟩ := SeparationQuotient.surjective_mk y
  have h := ENNReal.toReal_mono (G.finite (w,z) (v,q)) (hB (w,z) (v,q))
  rw [edist_dist,Real.dist_eq,ENNReal.toReal_ofReal (abs_nonneg _)] at h
  change |graftClippedHeight g B w z.val-graftClippedHeight g B v q.val| ≤
    graftedChainDistance g (w,z) (v,q) at h
  change graftedChainDistance g (w,z) (v,q) ≤ r at hy
  have hZ : graftClippedHeight g B w z.val ≤ C := by
    change graftClippedHeight g B w z.val ≤ graftClippedHeight g B v q.val+r
    have he := (le_abs_self (graftClippedHeight g B w z.val -
      graftClippedHeight g B v q.val)).trans (h.trans hy)
    linarith only [he]
  exact mem_iUnion.mpr ⟨w,z,hZ,rfl⟩

end WP.V5.Brownian.BC.GraftDeterministic
