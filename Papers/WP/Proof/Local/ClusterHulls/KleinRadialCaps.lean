import Papers.WP.Proof.Local.ClusterHulls.PlaneSeparation

/-! The ideal arcs of full Klein lines viewed from an interior center.
An outside ideal direction is separated from the center by the line. -/

noncomputable section
set_option autoImplicit false
open Set Metric Relation
open scoped UpperHalfPlane Topology

namespace WP.V5.Local.ClusterHulls

open WP.Geometry.HyperbolicGaussBonnet

/-- Ideal directions on the far side of an affine chord, relative to zero. -/
def farIdealArc (f : ℂ →ᴬ[ℝ] ℝ) : Set ℂ :=
  {u | ‖u‖ = 1 ∧ 0 < f u}

def toIdealDirection (w : ℂ) : ℂ := (‖w‖⁻¹ : ℝ) • w

theorem affine_eval_radial (f : ℂ →ᴬ[ℝ] ℝ) (t : ℝ) (w : ℂ) :
    f (t • w) = f 0 + t * (f w - f 0) := by
  have h1 := f.contLinear_map_vsub (t • w) (0 : ℂ)
  have h2 := f.contLinear_map_vsub w (0 : ℂ)
  change f.contLinear (t • w - 0) = f (t • w) - f 0 at h1
  change f.contLinear (w - 0) = f w - f 0 at h2
  rw [sub_zero] at h2
  rw [sub_zero, map_smul, h2, smul_eq_mul] at h1
  linarith

theorem toIdealDirection_norm {w : ℂ} (hw : w ≠ 0) :
    ‖toIdealDirection w‖ = 1 := by
  rw [toIdealDirection, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)

theorem affine_arc_of_norm_le_one {f : ℂ →ᴬ[ℝ] ℝ} (h0 : f 0 < 0) {w : ℂ}
    (hball : ‖w‖ ≤ 1) (hpos : 0 < f w) : toIdealDirection w ∈ farIdealArc f := by
  have hw : w ≠ 0 := by rintro rfl; linarith
  refine ⟨toIdealDirection_norm hw, ?_⟩
  change 0 < f ((‖w‖⁻¹ : ℝ) • w)
  rw [affine_eval_radial]
  have hinv : 1 ≤ ‖w‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hw)).mpr hball
  nlinarith only [h0, hpos, mul_nonneg (sub_nonneg.mpr hinv)
    (sub_nonneg.mpr (h0.le.trans hpos.le))]

/-- An actual point of the chord has its radial direction strictly beyond
the chord in the closed disk. -/
theorem affine_arc_of_on_chord {f : ℂ →ᴬ[ℝ] ℝ} (h0 : f 0 < 0) {w : ℂ}
    (hball : ‖w‖ < 1) (hzero : f w = 0) : toIdealDirection w ∈ farIdealArc f := by
  have hw : w ≠ 0 := by rintro rfl; linarith
  refine ⟨toIdealDirection_norm hw, ?_⟩
  change 0 < f ((‖w‖⁻¹ : ℝ) • w)
  rw [affine_eval_radial, hzero]
  have hinv : 1 < ‖w‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hw)).mpr hball
  nlinarith only [mul_pos (sub_pos.mpr hinv) (neg_pos.mpr h0)]

theorem farIdealArc_isPreconnected {f : ℂ →ᴬ[ℝ] ℝ} (h0 : f 0 < 0) :
    IsPreconnected (farIdealArc f) := by
  let C := closedBall (0 : ℂ) 1 ∩ {w | 0 < f w}
  have hside : {w | 0 < f w} = {w | -f 0 < f.contLinear w} := by
    ext w
    have he := f.contLinear_map_vsub w (0 : ℂ)
    change f.contLinear (w - 0) = f w - f 0 at he
    simp only [sub_zero] at he
    simp only [Set.mem_ofPred_eq, he, lt_sub_iff_add_lt, neg_add_cancel]
  have hC : Convex ℝ C := (convex_closedBall _ _).inter
    (hside.symm ▸ convex_halfSpace_gt f.contLinear.toLinearMap.isLinear (-f 0))
  have hz (w : ℂ) (hw : w ∈ C) : w ≠ 0 := by
    rintro rfl
    exact (not_lt_of_ge h0.le) hw.2
  have hc : ContinuousOn toIdealDirection C := by
    exact (continuous_norm.continuousOn.inv₀ fun w hw => norm_ne_zero_iff.mpr (hz w hw)).smul
      continuousOn_id
  have he : toIdealDirection '' C = farIdealArc f := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact affine_arc_of_norm_le_one h0 (by simpa only [mem_closedBall, dist_zero_right] using hw.1) hw.2
    · intro hu
      have hn := hu.1
      refine ⟨u, ⟨by simp [hn], hu.2⟩, ?_⟩
      simp only [toIdealDirection, hn, inv_one, one_smul]
  rw [← he]
  exact hC.isPreconnected.image _ hc

private theorem first_chord_crossing {f : ℂ →ᴬ[ℝ] ℝ} (h0 : f 0 < 0)
    {u : ℂ} (hu : u ∈ farIdealArc f) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f (t • u) = 0 ∧ ∀ s : ℝ, t ≤ s → 0 ≤ f (s • u) := by
  have hpos : 0 < f u - f 0 := sub_pos.mpr (h0.trans hu.2)
  let t := -f 0 / (f u - f 0)
  have ht : t * (f u - f 0) = -f 0 :=
    (div_mul_cancel₀ _ hpos.ne')
  refine ⟨t, ⟨div_pos (neg_pos.mpr h0) hpos, (div_lt_one hpos).mpr (by linarith only [hu.2])⟩,
    ?_, ?_⟩
  · rw [affine_eval_radial, ht, add_neg_cancel]
  · intro s hs
    rw [affine_eval_radial]
    linarith only [ht, mul_le_mul_of_nonneg_right hs hpos.le]

/-- If both lines lie strictly on the center side of the other, their open
ideal arcs are disjoint. The later crossing of a common ray would violate
one of the stated halfspace inclusions. -/
theorem farIdealArc_disjoint {f g : ℂ →ᴬ[ℝ] ℝ} (hf : f 0 < 0) (hg : g 0 < 0)
    (hfg : ∀ w : ℂ, ‖w‖ < 1 → f w = 0 → g w < 0)
    (hgf : ∀ w : ℂ, ‖w‖ < 1 → g w = 0 → f w < 0) :
    Disjoint (farIdealArc f) (farIdealArc g) := by
  apply Set.disjoint_left.mpr
  intro u huf hug
  obtain ⟨t, ht, htf, htm⟩ := first_chord_crossing hf huf
  obtain ⟨s, hs, hsg, hsm⟩ := first_chord_crossing hg hug
  have hnorm (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ‖x • u‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1.le, huf.1, mul_one]
    exact hx.2
  rcases le_total t s with h | h
  · exact (not_lt_of_ge (htm s h)) (hgf (s • u) (hnorm s hs) hsg)
  · exact (not_lt_of_ge (hsm t h)) (hfg (t • u) (hnorm t ht) htf)

end WP.V5.Local.ClusterHulls
