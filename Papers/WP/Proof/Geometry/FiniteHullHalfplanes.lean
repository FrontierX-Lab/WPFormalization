import Papers.WP.Proof.Geometry.SupportingCircularSectors

noncomputable section
open Set Metric
open WP.Geometry.FiniteHalfspaces WP.Geometry.CircularSectors

namespace WP.Geometry.PlanarRays

/-- No nonzero real linear functional can be nonpositive on all center-directions to a
finite generating set when the center lies in the true interior of its convex hull. -/
theorem exists_vertex_linear_pos (V : Finset ℂ) (c : ℂ)
    (hc : c ∈ interior (convexHull ℝ (V : Set ℂ)))
    (f : ℂ →L[ℝ] ℝ) (hf : f ≠ 0) : ∃ v ∈ V, 0 < f (v - c) := by
  by_contra! hn
  let g : ℂ →ᴬ[ℝ] ℝ := f.toContinuousAffineMap - ContinuousAffineMap.const ℝ ℂ (f c)
  have hglin : g.contLinear ≠ 0 := by simpa [g] using hf
  let fs : Fin 1 → ℂ →ᴬ[ℝ] ℝ := fun _ => g
  have hsub : (V : Set ℂ) ⊆ affineRegion fs := by
    intro v hv i
    change f v - f c ≤ 0
    simpa only [map_sub] using hn v hv
  have hHull := convexHull_min hsub (convex_affineRegion fs)
  have hInt : c ∈ interior (affineRegion fs) := interior_mono hHull hc
  have hneg := supporting_value_at_center_neg fs 0 hglin c hInt
  change f c - f c < 0 at hneg
  linarith

theorem exists_vertex_linear_neg (V : Finset ℂ) (c : ℂ)
    (hc : c ∈ interior (convexHull ℝ (V : Set ℂ)))
    (f : ℂ →L[ℝ] ℝ) (hf : f ≠ 0) : ∃ v ∈ V, f (v - c) < 0 := by
  obtain ⟨v, hv, hp⟩ := exists_vertex_linear_pos V c hc (-f) (neg_ne_zero.mpr hf)
  change 0 < -f (v - c) at hp
  exact ⟨v, hv, neg_pos.mp hp⟩

/-- The actual imaginary coordinate after dividing by a nonzero center ray. -/
def rotatedImagLinear (d : ℂ) : ℂ →L[ℝ] ℝ where
  toFun z := (z / d).im
  map_add' z w := by simp only [add_div, Complex.add_im]
  map_smul' r z := by
    change (((r : ℂ) * z) / d).im = r * (z / d).im
    rw [mul_div_assoc]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  cont := by fun_prop

@[simp] theorem rotatedImagLinear_apply (d z : ℂ) : rotatedImagLinear d z = (z / d).im := rfl

theorem rotatedImagLinear_ne_zero (d : ℂ) (hd : d ≠ 0) : rotatedImagLinear d ≠ 0 := by
  intro hz
  have hh := congrArg (fun f : ℂ →L[ℝ] ℝ => f (Complex.I * d)) hz
  simp only [rotatedImagLinear_apply, mul_div_cancel_right₀ _ hd, zero_apply,
    Complex.I_im] at hh
  norm_num at hh

/-- A genuine vertex occurs in each of the two open halfplanes through the center. -/
theorem exists_vertex_rotated_im_neg (V : Finset ℂ) (c : ℂ)
    (hc : c ∈ interior (convexHull ℝ (V : Set ℂ))) (d : ℂ) (hd : d ≠ 0) :
    ∃ v ∈ V, ((v - c) / d).im < 0 :=
  by simpa only [rotatedImagLinear_apply] using
    exists_vertex_linear_neg V c hc (rotatedImagLinear d) (rotatedImagLinear_ne_zero d hd)

end WP.Geometry.PlanarRays
