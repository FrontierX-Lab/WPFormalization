import Papers.WP.Proof.Geometry.PositiveKleinHullTransport
import Papers.WP.Proof.Geometry.TwoIdealTriangleKleinFan

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set Metric

namespace WP.Geometry.HyperbolicGaussBonnet

theorem slKleinDenom_neg_I (S : SL(2, ℝ)) :
    kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) =
      2 * (S 0 1 ^ 2 + S 1 1 ^ 2) := by
  simp [kleinActionDenom]
  ring

theorem slKleinDenom_I (S : SL(2, ℝ)) :
    kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I =
      2 * (S 0 0 ^ 2 + S 1 0 ^ 2) := by
  simp [kleinActionDenom]
  ring

theorem slKleinNumer_neg_I (S : SL(2, ℝ)) :
    kleinActionNumer (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) =
      (⟨4 * S 0 1 * S 1 1, 2 * (S 0 1 ^ 2 - S 1 1 ^ 2)⟩ : ℂ) := by
  apply Complex.ext <;> simp [kleinActionNumer] <;> ring

theorem slKleinNumer_I (S : SL(2, ℝ)) :
    kleinActionNumer (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I =
      (⟨4 * S 0 0 * S 1 0, 2 * (S 0 0 ^ 2 - S 1 0 ^ 2)⟩ : ℂ) := by
  apply Complex.ext <;> simp [kleinActionNumer] <;> ring

theorem slKleinDenom_ideal_pos (S : SL(2, ℝ)) :
    0 < kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) ∧
      0 < kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I := by
  have hd : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using S.det_coe
  have hcol₀ : 0 < S 0 0 ^ 2 + S 1 0 ^ 2 := by
    by_contra hn
    have hle := le_of_not_gt hn
    have h₀ : S 0 0 = 0 := by nlinarith [sq_nonneg (S 1 0)]
    have h₁ : S 1 0 = 0 := by nlinarith [sq_nonneg (S 0 0)]
    rw [h₀, h₁] at hd
    norm_num at hd
  have hcol₁ : 0 < S 0 1 ^ 2 + S 1 1 ^ 2 := by
    by_contra hn
    have hle := le_of_not_gt hn
    have h₀ : S 0 1 = 0 := by nlinarith [sq_nonneg (S 1 1)]
    have h₁ : S 1 1 = 0 := by nlinarith [sq_nonneg (S 0 1)]
    rw [h₀, h₁] at hd
    norm_num at hd
  rw [slKleinDenom_neg_I, slKleinDenom_I]
  exact ⟨mul_pos (by norm_num) hcol₁, mul_pos (by norm_num) hcol₀⟩

/-- Genuine positivity on the whole source hull, including both ideal endpoints.
The older open-disk convex-hull theorem is not applied outside its hypotheses. -/
theorem slKleinDenom_pos_on_twoIdealHull (S : SL(2, ℝ)) (p : ℍ) :
    ∀ w ∈ zeroInfinityKleinFan p,
      0 < kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) w := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  have hc : Convex ℝ {w : ℂ | 0 < kleinActionDenom g w} := by
    intro x hx y hy a b ha hb hab
    change 0 < kleinActionDenom g x at hx
    change 0 < kleinActionDenom g y at hy
    change 0 < kleinActionDenom g (a • x + b • y)
    rw [kleinActionDenom_combo g x y a b hab]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : b = 1 := by linarith
      simpa only [zero_mul, zero_add, hb', one_mul] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  apply convexHull_min ?_ hc
  intro w hw
  rcases hw with rfl | rfl | rfl
  · exact (slKleinDenom_ideal_pos S).1
  · exact (slKleinDenom_ideal_pos S).2
  · exact kleinActionDenom_pos g _ (klein_norm_lt_one p)

/-- The full transported triangle is the convex hull of the actual rational SL images
of both ideal vertices and the actual Klein coordinate of the transported finite point. -/
def slTwoIdealKleinFan (S : SL(2, ℝ)) (p : ℍ) : Set ℂ :=
  convexHull ℝ {kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I),
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I, klein (S • p)}

theorem slTwoIdealKleinFan_eq_image (S : SL(2, ℝ)) (p : ℍ) :
    slTwoIdealKleinFan S p =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) '' zeroInfinityKleinFan p := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  have hh := fractionalAffine_image_convexHull_eq (kleinActionNumer g) (kleinActionDenom g)
    (kleinActionNumer_combo g) (kleinActionDenom_combo g)
    ({-Complex.I, Complex.I, klein p} : Set ℂ) (slKleinDenom_pos_on_twoIdealHull S p)
  change kleinAction g '' zeroInfinityKleinFan p =
    convexHull ℝ (kleinAction g '' ({-Complex.I, Complex.I, klein p} : Set ℂ)) at hh
  rw [image_insert_eq, image_insert_eq, image_singleton, kleinAction_klein] at hh
  exact hh.symm

theorem zeroInfinityKleinFan_subset_closedBall (p : ℍ) :
    zeroInfinityKleinFan p ⊆ closedBall (0 : ℂ) 1 := by
  apply convexHull_min ?_ (convex_closedBall (0 : ℂ) 1)
  intro w hw
  rcases hw with rfl | rfl | rfl
  · simp
  · simp
  · simpa only [mem_closedBall, dist_zero_right] using (klein_norm_lt_one p).le

theorem slTwoIdeal_ideal_norms (S : SL(2, ℝ)) :
    ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I)‖ = 1 ∧
      ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I‖ = 1 :=
  ⟨norm_kleinAction_of_norm_one _ _ (slKleinDenom_ideal_pos S).1.ne' (by simp),
    norm_kleinAction_of_norm_one _ _ (slKleinDenom_ideal_pos S).2.ne' (by simp)⟩

/-- Exact original-object transport: this is an actual SL image of the original
closed geodesic region, not a separately postulated three-point polygon model. -/
theorem sl_image_closedTwoIdeal_eq_klein_preimage (S : SL(2, ℝ)) (p : ℍ)
    (hp : 0 < p.re) :
    (fun z : ℍ => S • z) '' closedZeroInfinityTriangle p = klein ⁻¹' slTwoIdealKleinFan S p := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [closedZeroInfinityTriangle_eq_klein_preimage p hp] at hu
    rw [mem_preimage, slTwoIdealKleinFan_eq_image]
    exact ⟨klein u, hu, kleinAction_klein g u⟩
  · intro hz
    obtain ⟨w, hw, hwe⟩ := (by
      simpa only [mem_preimage, slTwoIdealKleinFan_eq_image, mem_image] using hz :
      ∃ w ∈ zeroInfinityKleinFan p, kleinAction g w = klein z)
    have hwle : ‖w‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using zeroInfinityKleinFan_subset_closedBall p hw
    have hwlt : ‖w‖ < 1 := by
      by_contra hn
      have he : ‖w‖ = 1 := le_antisymm hwle (le_of_not_gt hn)
      have hnorm := norm_kleinAction_of_norm_one g w
        (slKleinDenom_pos_on_twoIdealHull S p w hw).ne' he
      rw [hwe] at hnorm
      exact (ne_of_lt (klein_norm_lt_one z)) hnorm
    let u := kleinHomeomorph.symm ⟨w, by simpa only [mem_ball, dist_zero_right] using hwlt⟩
    have hu : klein u = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
    have huC : u ∈ closedZeroInfinityTriangle p := by
      rw [closedZeroInfinityTriangle_eq_klein_preimage p hp]
      simpa only [mem_preimage, hu] using hw
    refine ⟨u, huC, klein_injective ?_⟩
    change klein (g • u) = klein z
    rw [← kleinAction_klein, hu, hwe]

end WP.Geometry.HyperbolicGaussBonnet
