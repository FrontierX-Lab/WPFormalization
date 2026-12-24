import Papers.WP.Proof.Local.ClusterHulls.PlaneSeparation

/-! Choose explicit original Klein coordinates with the chosen affine
wall as second coordinate. Any transverse original line is a graph in
these same coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set _root_.Topology
open scoped UpperHalfPlane

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Local.ClusterHulls

private theorem realLinear_complex_coordinates (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = L 1 * z.re + L Complex.I * z.im := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul, mul_comm]

/-- Keep the actual signed affine wall as a chosen Cartesian coordinate. -/
theorem exists_original_klein_coordinates_with_wall (b : ℂ →ᴬ[ℝ] ℝ) (p : ℍ)
    (hp : b (klein p) = 0) (hB : b.contLinear ≠ 0) :
    ∃ E : ℂ ≃L[ℝ] (ℝ × ℝ),
      IsOpenEmbedding (fun z : ℍ => E (klein z - klein p)) ∧
      ∀ z : ℍ, (E (klein z - klein p)).2 = b (klein z) := by
  let u := b.contLinear 1
  let v := b.contLinear Complex.I
  let F := ((v • Complex.reCLM) - (u • Complex.imCLM)).prod b.contLinear
  have hDet : 0 < u ^ 2 + v ^ 2 := by
    by_contra! h
    have hu : u = 0 := by nlinarith only [h, sq_nonneg v]
    have hv : v = 0 := by nlinarith only [h, sq_nonneg u]
    apply hB
    ext z
    rw [realLinear_complex_coordinates]
    change u * z.re + v * z.im = 0
    simp only [hu,hv,zero_mul,add_zero]
  have hKer (z : ℂ) (hz : F z = 0) : z = 0 := by
    have h₁ : v * z.re - u * z.im = 0 := congrArg Prod.fst hz
    have h₂ : u * z.re + v * z.im = 0 := by
      rw [← realLinear_complex_coordinates]
      exact congrArg Prod.snd hz
    have hre : (u^2 + v^2) * z.re = 0 := by linear_combination v*h₁+u*h₂
    have him : (u^2 + v^2) * z.im = 0 := by linear_combination (-u)*h₁+v*h₂
    exact Complex.ext ((mul_eq_zero.mp hre).resolve_left hDet.ne')
      ((mul_eq_zero.mp him).resolve_left hDet.ne')
  have hInj : Function.Injective F := by
    intro x y h
    apply sub_eq_zero.mp
    exact hKer (x-y) (by rw [map_sub,h,sub_self])
  have hSurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := ℂ) (V₂ := ℝ × ℝ) (by simp [Complex.finrank_real_complex])
      (f := F.toLinearMap)).mp hInj
  let E := ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj)
  refine ⟨E, E.toHomeomorph.isOpenEmbedding.comp
    ((Homeomorph.subRight (klein p)).isOpenEmbedding.comp klein_chart_openEmbedding), ?_⟩
  intro z
  change b.contLinear (klein z - klein p) = b (klein z)
  simpa only [vsub_eq_sub,hp,sub_zero] using b.contLinear_map_vsub (klein z) (klein p)

/-- The exact complete geodesic through the base point has a graph
equation in any actual affine Klein coordinates in which it contains a
point of nonzero height. -/
theorem original_klein_transverse_line_is_graph (p q : ℍ) (E : ℂ ≃L[ℝ] (ℝ × ℝ))
    (a : ℝ → ℍ) (ha : Isometry a) (hp : p ∈ range a) (hq : q ∈ range a)
    (hQ : (E (klein q - klein p)).2 ≠ 0) :
    ∃ m : ℝ, ∀ z : ℍ, z ∈ range a ↔
      (E (klein z - klein p)).1 = m * (E (klein z - klein p)).2 := by
  obtain ⟨b, hB, hLine⟩ := exists_affine_of_isLine (show IsLine (range a) from ⟨a,ha,rfl⟩)
  have hB₀ := (hLine p).mpr hp
  let T := b.contLinear.comp E.symm.toContinuousLinearMap
  let l := T (1, 0)
  let m := T (0, 1)
  have hT (w : ℝ × ℝ) : T w = l * w.1 + m * w.2 := by
    have hw : w = w.1 • ((1,0) : ℝ × ℝ) + w.2 • ((0,1) : ℝ × ℝ) := by
      apply Prod.ext <;> simp
    calc
      _ = T (w.1 • ((1,0) : ℝ × ℝ) + w.2 • ((0,1) : ℝ × ℝ)) := congrArg T hw
      _ = _ := by rw [map_add,map_smul,map_smul]; simp only [l,m,smul_eq_mul,mul_comm]
  have hEq (z : ℍ) : T (E (klein z - klein p)) = b (klein z) := by
    change b.contLinear (E.symm (E (klein z - klein p))) = b (klein z)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    simpa only [vsub_eq_sub,hB₀,sub_zero] using b.contLinear_map_vsub (klein z) (klein p)
  have hL : l ≠ 0 := by
    intro h0
    have hq' := (hLine q).mpr hq
    rw [← hEq,hT,h0,zero_mul,zero_add] at hq'
    have hm := (mul_eq_zero.mp hq').resolve_right hQ
    apply hB
    ext v
    have h := hT (E v)
    change b.contLinear (E.symm (E v)) = _ at h
    change b.contLinear v = 0
    simpa only [ContinuousLinearEquiv.symm_apply_apply,h0,hm,zero_mul,add_zero] using h
  refine ⟨-m/l,fun z => ?_⟩
  rw [← hLine,← hEq,hT,div_mul_eq_mul_div,eq_div_iff hL]
  constructor <;> intro h <;> linear_combination h

end WP.Geometry.HyperbolicModel.ConvexDomain
