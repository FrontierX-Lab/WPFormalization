import Papers.WP.Proof.Geometry.ActualDirichletRayGaps
import Papers.WP.Proof.Geometry.AffineSupportingFaces

noncomputable section
open Set Metric
open WP.Geometry.PlanarRays WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

namespace WP.Geometry.CyclicBoundary

/-- Real coordinate after division by an actual center direction. -/
def rotatedRealLinear (d : ℂ) : ℂ →L[ℝ] ℝ where
  toFun z := (z / d).re
  map_add' z w := by simp only [add_div, Complex.add_re]
  map_smul' r z := by
    change (((r : ℂ) * z) / d).re = r * (z / d).re
    rw [mul_div_assoc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  cont := by fun_prop

/-- The actual affine line through normalized endpoints 1 and u; zero is on its negative
side when u.im > 0.  No supporting property is included in this definition. -/
def normalizedEdgeValue (u v : ℂ) : ℝ :=
  u.im * v.re + (1 - u.re) * v.im - u.im

def neighbourEdgeAffine (c a b : ℂ) : ℂ →ᴬ[ℝ] ℝ :=
  let d := a - c
  let u := (b - c) / d
  let L : ℂ →L[ℝ] ℝ := u.im • rotatedRealLinear d + (1 - u.re) • rotatedImagLinear d
  L.toContinuousAffineMap - ContinuousAffineMap.const ℝ ℂ (L c + u.im)

theorem neighbourEdgeAffine_apply (c a b z : ℂ) :
    neighbourEdgeAffine c a b z = normalizedEdgeValue ((b - c) / (a - c)) ((z - c) / (a - c)) := by
  let d := a - c
  let u := (b - c) / d
  change u.im * (z / d).re + (1 - u.re) * (z / d).im -
    (u.im * (c / d).re + (1 - u.re) * (c / d).im + u.im) =
      u.im * ((z - c) / d).re + (1 - u.re) * ((z - c) / d).im - u.im
  rw [sub_div, Complex.sub_re, Complex.sub_im]
  ring

theorem coordinate_decomposition (u v : ℂ) (hu : u.im ≠ 0) :
    v = ((v.re * u.im - v.im * u.re) / u.im) • (1 : ℂ) + (v.im / u.im) • u := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
    field_simp
    ring
  · simp only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero, zero_add]
    simp [hu]

theorem normalizedEdgeValue_coefficients (u v : ℂ) (hu : u.im ≠ 0) :
    normalizedEdgeValue u v = u.im *
      ((v.re * u.im - v.im * u.re) / u.im + v.im / u.im - 1) := by
  unfold normalizedEdgeValue
  field_simp
  ring

theorem centre_basis_decomposition (c a b x : ℂ) (ha : a - c ≠ 0)
    (hu : ((b - c) / (a - c)).im ≠ 0) :
    x - c =
      (((((x - c) / (a - c)).re * ((b - c) / (a - c)).im -
        ((x - c) / (a - c)).im * ((b - c) / (a - c)).re) /
        ((b - c) / (a - c)).im)) • (a - c) +
      (((x - c) / (a - c)).im / ((b - c) / (a - c)).im) • (b - c) := by
  have hh := congrArg (fun z : ℂ => z * (a - c))
    (coordinate_decomposition ((b - c) / (a - c)) ((x - c) / (a - c)) hu)
  simpa only [Complex.real_smul, add_mul, mul_assoc, one_mul, div_mul_cancel₀ _ ha] using hh

theorem neighbourEdgeAffine_center (c a b : ℂ) :
    neighbourEdgeAffine c a b c = -((b - c) / (a - c)).im := by
  rw [neighbourEdgeAffine_apply]
  simp [normalizedEdgeValue]

theorem neighbourEdgeAffine_left (c a b : ℂ) (ha : a - c ≠ 0) :
    neighbourEdgeAffine c a b a = 0 := by
  rw [neighbourEdgeAffine_apply, div_self ha]
  simp [normalizedEdgeValue]

theorem neighbourEdgeAffine_right (c a b : ℂ) : neighbourEdgeAffine c a b b = 0 := by
  rw [neighbourEdgeAffine_apply]
  unfold normalizedEdgeValue
  ring

theorem neighbourEdgeAffine_linear_ne_zero (c a b : ℂ) (ha : a - c ≠ 0)
    (hu : 0 < ((b - c) / (a - c)).im) : (neighbourEdgeAffine c a b).contLinear ≠ 0 := by
  intro hn
  have hh := (neighbourEdgeAffine c a b).contLinear_map_vsub a c
  rw [hn, neighbourEdgeAffine_left c a b ha, neighbourEdgeAffine_center] at hh
  change 0 = 0 - -((b - c) / (a - c)).im at hh
  linarith

/-- A zero of an actual nonconstant supporting affine comparison lies on the genuine
frontier of any set lying in its negative halfspace. -/
theorem supporting_zero_mem_frontier (S : Set ℂ) (f : ℂ →ᴬ[ℝ] ℝ) (hf : f.contLinear ≠ 0)
    (hs : ∀ z ∈ S, f z ≤ 0) {x : ℂ} (hx : x ∈ S) (hfx : f x = 0) : x ∈ frontier S := by
  let fs : Fin 1 → ℂ →ᴬ[ℝ] ℝ := fun _ => f
  have hsub : S ⊆ affineRegion fs := fun z hz _ => hs z hz
  have hxR : x ∈ affineRegion fs := hsub hx
  have hfront := affineContact_subset_frontier fs 0 hf ⟨hxR, hfx⟩
  apply (mem_frontier_iff_notMem_interior hx).mpr
  intro hi
  exact Set.disjoint_left.mp disjoint_interior_frontier (interior_mono hsub hi) hfront

end WP.Geometry.CyclicBoundary
