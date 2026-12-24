import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRetainedCuspCollar

/-! Nearest original sites sufficiently deep in an actual retained cusp
belong to its minimal relative-height cohort. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Discreteness supplies a uniform positive gap above the attained minimum
of original relative squared lower-left entries. -/
theorem actual_origin_relative_site_square_gap (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (hDistinct : ∀ a : Γ, (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q) 1 0 ≠ 0)
    (a : Γ) (hMin : ∀ b : Γ,
      (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q) 1 0 ^ 2 ≤
      (P⁻¹ * ((b⁻¹ : Γ) : SL(2, ℝ)) * Q) 1 0 ^ 2) :
    let q (b : Γ) := (P⁻¹ * ((b⁻¹ : Γ) : SL(2, ℝ)) * Q) 1 0 ^ 2
    ∃ δ : ℝ, 0 < δ ∧ ∀ b, q b = q a ∨ q a + δ ≤ q b := by
  intro q
  let C := q a + 1
  have ha : 0 < q a := sq_pos_of_ne_zero (hDistinct a)
  have hC : 0 < C := by dsimp only [C]; linarith
  let T : Set ℝ := {t | ∃ b : Γ, t = q b ∧ t ≤ C}
  have ht : T.Finite :=
    actual_origin_relative_site_square_sublevel_finite Γ P Q p f hp hP hQ hDistinct C hC
  let U := insert C (T ∩ Ioi (q a))
  have hu : U.Finite := (ht.inter_of_left _).insert C
  obtain ⟨s,hs,hSmall⟩ := exists_min_image U id hu (by exact ⟨C, mem_insert C _⟩)
  have hsa : q a < s := by
    rcases mem_insert_iff.mp hs with h | h
    · rw [h]; dsimp only [C]; linarith
    · exact h.2
  have hsC : s ≤ C := hSmall C (mem_insert C _)
  refine ⟨s - q a, sub_pos.mpr hsa, fun b => ?_⟩
  have hba : q a ≤ q b := hMin b
  rcases hba.eq_or_lt with h | h
  · exact Or.inl h.symm
  right
  have hsB : s ≤ q b := by
    by_cases hb : q b ≤ C
    · exact hSmall _ (mem_insert_of_mem _ ⟨⟨b,rfl,hb⟩,h⟩)
    · exact hsC.trans (le_of_not_ge hb)
  linarith

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The reciprocal physical height in a retained cusp frame is a positive
quadratic in the horizontal distance to the original ideal site. -/
theorem actual_origin_relative_reciprocal_height (P Q : SL(2, ℝ)) (a : Γ) (z : ℍ)
    (ha : (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q) 1 0 ≠ 0) :
    let N := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q
    let x := -(N 1 1 / N 1 0)
    1 / ((P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))) • (Q • z)).im =
      (N 1 0)^2 * ((z.re - x)^2 + z.im^2) / z.im := by
  intro N x
  rw [←mul_smul]
  let g := Matrix.SpecialLinearGroup.mapGL ℝ N
  let d := UpperHalfPlane.denom g z
  change 1 / (g • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change 1 / (|N.val.det| * z.im / Complex.normSq d) = _
  rw [N.property,abs_one,one_mul,one_div_div]
  have hx : N 1 1 = -x * N 1 0 := by
    rw [show x = _ from rfl,neg_neg,div_mul_cancel₀ _ ha]
  have hDRe : d.re = N 1 0 * (z.re - x) := by
    change (((N 1 0 : ℝ) : ℂ) * (z : ℂ) + ((N 1 1 : ℝ) : ℂ)).re = _
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,UpperHalfPlane.coe_re]
    rw [hx]
    ring
  have hDIm : d.im = N 1 0 * z.im := by
    change (((N 1 0 : ℝ) : ℂ) * (z : ℂ) + ((N 1 1 : ℝ) : ℂ)).im = _
    simp [Complex.mul_im]
  congr 1
  rw [Complex.normSq_apply,hDRe,hDIm]
  ring

set_option maxHeartbeats 2000000 in
-- The score comparison expands the exact original matrix and cusp-period identities.
/-- At sufficiently large retained-cusp height, every nearest original
site has the minimal relative square. The threshold is uniform horizontally. -/
theorem actual_retained_cusp_nearest_site_has_minimal_square (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (hDistinct : ∀ a : Γ, (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q) 1 0 ≠ 0) :
    let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    let q (a : Γ) := (M a * Q) 1 0 ^ 2
    ∃ (H : ℝ) (a : Γ), 0 < H ∧ (∀ b, q a ≤ q b) ∧
      ∀ (z : ℍ), H ≤ z.im → ∀ b : Γ,
        (∀ c : Γ, 1 / (M b • (Q • z)).im ≤ 1 / (M c • (Q • z)).im) → q b = q a := by
  intro M q
  obtain ⟨a,hMin⟩ := actual_origin_relative_site_square_minimum Γ P Q p f hp hP hQ hDistinct
  obtain ⟨δ,hδ,hGap⟩ := actual_origin_relative_site_square_gap Γ P Q p f hp hP hQ hDistinct a hMin
  have ha : 0 < q a := sq_pos_of_ne_zero (hDistinct a)
  let H := 1 + q a / δ
  have hH : 1 ≤ H := by dsimp only [H]; linarith [div_pos ha hδ]
  refine ⟨H,a,zero_lt_one.trans_le hH,hMin,?_⟩
  intro z hz b hb
  rcases hGap b with he | he
  · exact he
  let x (c : Γ) := -((M c * Q) 1 1 / (M c * Q) 1 0)
  let n : ℤ := ⌊z.re - x a⌋
  let c := f ^ n * a
  have hShift := actual_origin_relative_site_integer_translate Γ P Q a f hQ n (hDistinct a)
  have hc : q c = q a := hShift.1
  have hxc : x c = x a + (n : ℝ) := hShift.2
  have hL : 0 ≤ z.re - x c := by rw [hxc]; linarith only [Int.floor_le (z.re - x a)]
  have hR : z.re - x c ≤ 1 := by rw [hxc]; linarith only [Int.lt_floor_add_one (z.re - x a)]
  have hDist : (z.re - x c)^2 ≤ 1 := by nlinarith only [mul_nonneg hL (sub_nonneg.mpr hR), hR]
  have hB := actual_origin_relative_reciprocal_height Γ P Q b z (hDistinct b)
  have hC := actual_origin_relative_reciprocal_height Γ P Q c z (hDistinct c)
  change 1 / (M b • (Q • z)).im = q b * ((z.re - x b)^2 + z.im^2) / z.im at hB
  change 1 / (M c • (Q • z)).im = q c * ((z.re - x c)^2 + z.im^2) / z.im at hC
  have hScore := hb c
  rw [hB,hC,hc] at hScore
  have hUnscaled := (div_le_div_iff_of_pos_right z.im_pos).mp hScore
  have hIm : 1 ≤ z.im := hH.trans hz
  have hImSq : z.im ≤ z.im^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hIm) z.im_pos.le]
  have hδSq : q a < δ * z.im^2 := by
    have hδH : δ * H = δ + q a := by dsimp only [H]; field_simp [hδ.ne']
    calc
      q a < δ + q a := by linarith
      _ = δ * H := hδH.symm
      _ ≤ δ * z.im^2 := mul_le_mul_of_nonneg_left (hz.trans hImSq) hδ.le
  have hBelow := mul_le_mul_of_nonneg_right he (sq_nonneg z.im)
  have hNonneg := mul_nonneg (ha.le.trans (hMin b)) (sq_nonneg (z.re - x b))
  have hAbove := mul_le_mul_of_nonneg_left hDist ha.le
  nlinarith only [hUnscaled,hδSq,hBelow,hAbove,hNonneg]

/-- In a sufficiently high original retained cusp, the nearest origin sites
have at most two distinct ideal poles. Thus no positive three-site center
can escape through this end. -/
theorem actual_retained_cusp_no_three_nearest_poles_high (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (hDistinct : ∀ a : Γ, (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q) 1 0 ≠ 0) :
    let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    ∃ H : ℝ, 0 < H ∧ ∀ (z : ℍ), H ≤ z.im → ∀ a b c : Γ,
      (∀ d : Γ, 1 / (M a • (Q • z)).im ≤ 1 / (M d • (Q • z)).im) →
      (∀ d : Γ, 1 / (M b • (Q • z)).im ≤ 1 / (M d • (Q • z)).im) →
      (∀ d : Γ, 1 / (M c • (Q • z)).im ≤ 1 / (M d • (Q • z)).im) →
      originKleinPole (M a) = originKleinPole (M b) ∨
      originKleinPole (M a) = originKleinPole (M c) ∨
      originKleinPole (M b) = originKleinPole (M c) := by
  intro M
  obtain ⟨H,m,hH,_,hNear⟩ :=
    actual_retained_cusp_nearest_site_has_minimal_square Γ P Q p f hp hP hQ hDistinct
  refine ⟨H,hH,?_⟩
  intro z hz a b c ha hb hc
  let x (d : Γ) := -((M d * Q) 1 1 / (M d * Q) 1 0)
  let q := (M m * Q) 1 0 ^ 2
  have hq : 0 < q := sq_pos_of_ne_zero (hDistinct m)
  let S (d : Γ) := 1 / (M d • (Q • z)).im
  have hScore (d : Γ) (hd : ∀ e, S d ≤ S e) :
      S d = q * ((z.re - x d)^2 + z.im^2) / z.im := by
    have h := actual_origin_relative_reciprocal_height Γ P Q d z (hDistinct d)
    change S d = (M d * Q) 1 0 ^ 2 * ((z.re - x d)^2 + z.im^2) / z.im at h
    have hD : (M d * Q) 1 0 ^ 2 = q := hNear z hz d hd
    rwa [hD] at h
  have hChoice (d : Γ) (hd : ∀ e, S d ≤ S e) :
      x d = x a ∨ x d = 2 * z.re - x a := by
    have hEq : S d = S a := (hd a).antisymm (ha d)
    rw [hScore d hd,hScore a ha] at hEq
    have hSq := mul_left_cancel₀ hq.ne'
      ((div_left_inj' z.im_ne_zero).mp hEq)
    have hProduct : (x d - x a) * (x d + x a - 2 * z.re) = 0 := by
      nlinarith only [hSq]
    rcases mul_eq_zero.mp hProduct with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linarith only [h])
  have hPole (d e : Γ) (he : x d = x e) : originKleinPole (M d) = originKleinPole (M e) := by
    have hd := originKleinPole_precompose Q (M d * Q)
    have he' := originKleinPole_precompose Q (M e * Q)
    rw [mul_inv_cancel_right,originPole_eq_finiteKleinIdeal _ (hDistinct d)] at hd
    rw [mul_inv_cancel_right,originPole_eq_finiteKleinIdeal _ (hDistinct e)] at he'
    change originKleinPole (M d) = kleinAction _ (finiteKleinIdeal (x d)) at hd
    change originKleinPole (M e) = kleinAction _ (finiteKleinIdeal (x e)) at he'
    rw [hd,he',he]
  rcases hChoice b hb with hB | hB
  · exact Or.inl (hPole a b hB.symm)
  rcases hChoice c hc with hC | hC
  · exact Or.inr (Or.inl (hPole a c hC.symm))
  · exact Or.inr (Or.inr (hPole b c (hB.trans hC.symm)))

end WP.V5.Brownian.BC
