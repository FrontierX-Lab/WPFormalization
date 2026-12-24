import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshNormal
/-! Uniform mesh size and the metric frame from the actual smooth surface. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff InnerProductSpace

namespace WP.V5.Spectral.PlanarCutoffs.Mesh
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {X : ProperPointedMeasured} (g : SmoothRealization X)

theorem size_choice {K ε : ℝ} (hK : 0 < K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 60 * δ < ε ∧ K * (60 * δ) ^ 2 ≤ margin / 32 := by
  have hm := margin_pos
  let δ := min (ε / 100) (Real.sqrt (margin / (128000 * K)))
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ ε / 100 := min_le_left _ _
  have h₂ : δ ^ 2 ≤ margin / (128000 * K) := by
    apply (pow_le_pow_left₀ hd.le (min_le_right _ _) 2).trans
    rw [Real.sq_sqrt (by positivity)]
  have h₃ := (le_div_iff₀ (by positivity : 0 < 128000 * K)).mp h₂
  exact ⟨δ, hd, by linarith, by linarith⟩

theorem normalized_frame {K ε δ : ℝ} (hK : 0 < K) (he : 0 < ε)
    (hκ : letI := g.charts; ∀ p : X, |gaussianCurvature g.weight p| ≤ K)
    (hi : letI := g.charts; ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight)
    (hd : 0 < δ) (hδ : 60 * δ < ε) (hs : K * (60 * δ) ^ 2 ≤ margin / 32) :
    Nonempty (Frame X δ margin) := by
  let _ := g.charts
  obtain ⟨L⟩ := rays_exist g he hi
  let f := fun x y => δ⁻¹ • L.vector x y
  have hf (x y : X) : ‖f x y‖ = dist x y / δ := by
    unfold f
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
      L.size_vector, inv_mul_eq_div]
  refine ⟨⟨hd, margin_pos, margin_small, f, hf, ?_, ?_⟩⟩
  · intro x v hv
    have h : ‖δ • v‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
      nlinarith
    obtain ⟨y, hy⟩ := L.onto_vector x _ hi h
    exact ⟨y, by simp only [f, hy, inv_smul_smul₀ hd.ne']⟩
  · intro x y p hy hp
    rw [hf, div_le_iff₀ hd] at hy hp
    have ht : dist x y + dist x p ≤ 60 * δ := by linarith
    have hm : margin ≤ 1 := margin_small.trans (by norm_num)
    have h := L.hinge x y p hK he margin_pos hm hκ hi (ht.trans_lt hδ)
      ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg dist_nonneg dist_nonneg) ht 2) hK.le).trans hs)
    rw [hf, hf]
    unfold f
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
      inv_mul_eq_div, div_pow, div_pow, div_pow, ← sub_div, abs_div,
      abs_of_pos (by positivity : 0 < δ ^ 2), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem uniform_triangulation {K ε : ℝ} (hK : 0 < K) (he : 0 < ε) :
    ∃ (A L : NNReal) (D : ℝ), 0 < A ∧ 0 < L ∧ 0 < D ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] (g : SmoothRealization X),
        letI := g.charts
        (∀ p : X, |gaussianCurvature g.weight p| ≤ K) →
        ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight →
        Nonempty (ClosedSurfaceTriangulation X A L D) := by
  obtain ⟨δ, hd, hδ, hs⟩ := size_choice hK he
  refine ⟨inverseScale δ, forwardScale δ, 12 * δ, inverseScale_pos hd, forwardScale_pos hd,
    by positivity, ?_⟩
  intro X _ g
  let _ := g.charts
  intro hκ hi
  obtain ⟨F⟩ := normalized_frame g hK he hκ hi hd hδ hs
  exact triangulation X F le_rfl

end WP.V5.Spectral.PlanarCutoffs.Mesh
