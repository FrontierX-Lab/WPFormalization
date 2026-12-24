import Papers.WP.Proof.Local.CoreCover.KleinIdealHulls

/-! A supporting affine line through an actual finite point of the ideal
hull contains two distinct genuine ideal ends. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.CoreCover

open WP.Geometry.HyperbolicGaussBonnet

private theorem convex_distance_affine_bound (f : ℂ →ᴬ[ℝ] ℝ) (y : ℂ) (e c : ℝ) :
    Convex ℝ {z : ℂ | dist z y ≤ e + c * (-f z)} := by
  intro x hx z hz a b ha hb hab
  change dist (a • x + b • z) y ≤ e + c * (-f (a • x+b • z))
  have hC : a • x + b • z - y = a • (x-y) + b • (z-y) := by
    have he : a • y+b • y = y := by rw [← add_smul,hab,one_smul]
    calc
      a • x+b • z-y = a • x+b • z-(a • y+b • y) := by rw [he]
      _ = a • (x-y)+b • (z-y) := by
        rw [smul_sub,smul_sub]
        abel
  have hAff : f (a • x + b • z) = a*f x+b*f z := by
    have ha' : a = 1-b := by linarith
    rw [ha',← AffineMap.lineMap_apply_module,ContinuousAffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring]
  rw [dist_eq_norm,hC,hAff]
  have hFirst := norm_add_le (a • (x-y)) (b • (z-y))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb,← dist_eq_norm,← dist_eq_norm] at hFirst
  exact hFirst.trans (by
    change dist x y ≤ e+c*(-f x) at hx
    change dist z y ≤ e+c*(-f z) at hz
    have h := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hz hb)
    calc
      _ ≤ a*(e+c*(-f x))+b*(e+c*(-f z)) := h
      _ = e+c*(-(a*f x+b*f z)) := by linear_combination e * hab)

private theorem max_zero_of_finite_support (W : Set ℍ) (f : ℂ →ᴬ[ℝ] ℝ)
    (hNeg : ∀ x ∈ kleinIdealEndpoints W, f x ≤ 0)
    {q : ℂ} (hq : q ∈ closedIdealHull W) (hqf : f q = 0) :
    ∃ y ∈ kleinIdealEndpoints W, f y = 0 := by
  let E := kleinIdealEndpoints W
  have hEN : E.Nonempty := by
    by_contra h
    have he : E = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    change q ∈ closure (convexHull ℝ E) at hq
    simp [he] at hq
  obtain ⟨y,hy,hMax⟩ := (kleinIdealEndpoints_compact W).exists_isMaxOn hEN f.continuous.continuousOn
  refine ⟨y,hy,le_antisymm (hNeg y hy) ?_⟩
  have hH : closedIdealHull W ⊆ {x | f x ≤ f y} := by
    apply closure_minimal _ (isClosed_le f.continuous continuous_const)
    exact convexHull_min (fun x hx => hMax hx)
      ((convex_Iic (f y)).affine_preimage f.toAffineMap)
  have hh := hH hq
  change f q ≤ f y at hh
  simpa only [hqf] using hh

theorem support_has_two_ideal_ends (W : Set ℍ) (f : ℂ →ᴬ[ℝ] ℝ)
    (hNeg : ∀ x ∈ closedIdealHull W, f x ≤ 0)
    {q : ℂ} (hq : q ∈ closedIdealHull W) (hqf : f q = 0) (hqN : ‖q‖ < 1) :
    ∃ y z, y ∈ kleinIdealEndpoints W ∧ z ∈ kleinIdealEndpoints W ∧
      f y = 0 ∧ f z = 0 ∧ y ≠ z := by
  let E := kleinIdealEndpoints W
  have hEsub : E ⊆ closedIdealHull W := fun _ h => subset_closure (subset_convexHull ℝ _ h)
  obtain ⟨y,hy,hyf⟩ := max_zero_of_finite_support W f (fun x hx => hNeg x (hEsub hx)) hq hqf
  have hYn : ‖y‖ = 1 := by simpa [mem_sphere,dist_zero_right] using hy.2
  by_contra! h
  have hOnly (x : ℂ) (hx : x ∈ E) (hxf : f x = 0) : x = y :=
    (h y x hy hx hyf hxf).symm
  have hNe : q ≠ y := by intro he; rw [he,hYn] at hqN; exact lt_irrefl _ hqN
  let e := dist q y / 2
  have he : 0 < e := half_pos (dist_pos.mpr hNe)
  let F := E ∩ (ball y e)ᶜ
  have hFc : IsCompact F := (kleinIdealEndpoints_compact W).inter_right isOpen_ball.isClosed_compl
  obtain ⟨δ,hδ,hGap⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ F, f x ≤ -δ := by
    by_cases hN : F.Nonempty
    · obtain ⟨w,hw,hmax⟩ := hFc.exists_isMaxOn hN f.continuous.continuousOn
      have hwne : w ≠ y := fun he' => hw.2 (he' ▸ mem_ball_self he)
      have hwf : f w < 0 := lt_of_le_of_ne (hNeg w (hEsub hw.1))
        (fun hz => hwne (hOnly w hw.1 hz))
      refine ⟨-f w,neg_pos.mpr hwf,fun x hx => ?_⟩
      have hX := hmax hx
      change f x ≤ f w at hX
      simpa only [neg_neg] using hX
    · exact ⟨1,zero_lt_one,fun x hx => (hN ⟨x,hx⟩).elim⟩
  let K : Set ℂ := {x | dist x y ≤ e+(2/δ)*(-f x)}
  have hKC : Convex ℝ K := convex_distance_affine_bound f y e (2/δ)
  have hClosed : IsClosed K :=
    isClosed_le (continuous_id.dist continuous_const)
      (continuous_const.add (continuous_const.mul f.continuous.neg))
  have hEK : E ⊆ K := by
    intro x hx
    change dist x y ≤ e+(2/δ)*(-f x)
    have hfn := hNeg x (hEsub hx)
    by_cases hB : x ∈ ball y e
    · exact (mem_ball.mp hB).le.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (neg_nonneg.mpr hfn)))
    · have hGap' := hGap x ⟨hx,hB⟩
      have hL : (2 / δ) * δ ≤ (2 / δ) * (-f x) :=
        mul_le_mul_of_nonneg_left (by linarith only [hGap']) (by positivity)
      rw [div_mul_cancel₀ _ hδ.ne'] at hL
      have hxN : ‖x‖ = 1 := by simpa [mem_sphere,dist_zero_right] using hx.2
      have hd : dist x y ≤ 2 := by
        have hh := dist_triangle x (0 : ℂ) y
        rw [dist_zero_right,dist_zero_left,hxN,hYn] at hh
        linarith
      exact hd.trans (by linarith only [hL,he])
  have hqK : q ∈ K := (closure_minimal (convexHull_min hEK hKC) hClosed) hq
  change dist q y ≤ e+(2/δ)*(-f q) at hqK
  rw [hqf, neg_zero,mul_zero,add_zero] at hqK
  exact (not_le_of_gt (half_lt_self (dist_pos.mpr hNe))) hqK

end WP.V5.Local.CoreCover
