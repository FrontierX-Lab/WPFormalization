import Papers.WP.Proof.Geometry.SLTwoIdealKleinTransport

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicGaussBonnet

def slTwoIdealTriangle (S : SL(2, ℝ)) (p : ℍ) : Set ℍ :=
  (fun z : ℍ => S • z) '' zeroInfinityTriangle p

def slClosedTwoIdealTriangle (S : SL(2, ℝ)) (p : ℍ) : Set ℍ :=
  (fun z : ℍ => S • z) '' closedZeroInfinityTriangle p

theorem slTwoIdeal_boundary_curve_vertices (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    slTwoIdealCurve S (zeroInfinityVerticalCurve p) 0 = ((S • p : ℍ) : ℂ) ∧
      slTwoIdealCurve S (circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p))
        (zeroInfinityAngle p) = ((S • p : ℍ) : ℂ) :=
  ⟨slTwoIdealCurve_at_vertex S p _ _ (zeroInfinityVerticalCurve_zero p),
    slTwoIdealCurve_at_vertex S p _ _ (circleCurve_zeroInfinity_finite_vertex p hp)⟩

/-- The increasing circle parameter is the actual boundary arc entering the transported
triangle from S•p, rather than an unrelated curve with a matching formal derivative. -/
theorem slTwoIdeal_circle_arc_mem (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) (t : ℝ)
    (hθ : zeroInfinityAngle p ≤ t) (ht : t < Real.pi) :
    ∃ z ∈ slClosedTwoIdealTriangle S p,
      (z : ℂ) = slTwoIdealCurve S
        (circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p)) t := by
  let u : ℍ := ⟨circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p) t,
    mul_pos (zeroInfinityRadius_pos p hp)
      (Real.sin_pos_of_pos_of_lt_pi ((zeroInfinityAngle_mem p hp).1.trans_le hθ) ht)⟩
  have hu : u ∈ closedZeroInfinityTriangle p := zeroInfinity_circle_arc_mem p hp t hθ ht
  refine ⟨S • u, ⟨u, hu, rfl⟩, ?_⟩
  exact (slTwoIdealCurve_at_vertex S u _ t rfl).symm

theorem slTwoIdeal_upward_curve_mem (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) (t : ℝ)
    (ht : 0 ≤ t) : ∃ z ∈ slClosedTwoIdealTriangle S p,
      (z : ℂ) = slTwoIdealCurve S (zeroInfinityVerticalCurve p) t := by
  let u : ℍ := ⟨zeroInfinityVerticalCurve p t, zeroInfinityVerticalCurve_im_pos p t⟩
  have hu : u ∈ closedZeroInfinityTriangle p := by
    apply zeroInfinity_upward_boundary_mem p u hp rfl
    change p.im ≤ p.im * Real.exp t
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr ht) p.im_pos.le
  refine ⟨S • u, ⟨u, hu, rfl⟩, ?_⟩
  exact (slTwoIdealCurve_at_vertex S u _ t rfl).symm

/-- All original geodesic sides remain actual isometric lines for the original metric. -/
theorem slTwoIdeal_side_geodesics (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    ∃ γ₀ γ₁ γ₂ : ℝ → ℍ, Isometry γ₀ ∧ Isometry γ₁ ∧ Isometry γ₂ ∧
      range γ₀ = (fun z : ℍ => S • z) '' {z : ℍ | z.re = 0} ∧
      range γ₁ = (fun z : ℍ => S • z) '' {z : ℍ | z.re = p.re} ∧
      range γ₂ = (fun z : ℍ => S • z) ''
        {z : ℍ | (z.re - zeroInfinityRadius p) ^ 2 + z.im ^ 2 = zeroInfinityRadius p ^ 2} := by
  obtain ⟨γ₀, h₀, he₀⟩ := vertical_isometric_line 0
  obtain ⟨γ₁, h₁, he₁⟩ := vertical_isometric_line p.re
  obtain ⟨γ₂, h₂, he₂⟩ := zeroInfinity_circle_geodesic p hp
  refine ⟨fun t => S • γ₀ t, fun t => S • γ₁ t, fun t => S • γ₂ t,
    slTwoIdeal_geodesic_transport S γ₀ h₀, slTwoIdeal_geodesic_transport S γ₁ h₁,
    slTwoIdeal_geodesic_transport S γ₂ h₂, ?_, ?_, ?_⟩
  · change range ((fun z : ℍ => S • z) ∘ γ₀) = _
    rw [range_comp, he₀]
  · change range ((fun z : ℍ => S • z) ∘ γ₁) = _
    rw [range_comp, he₁]
  · change range ((fun z : ℍ => S • z) ∘ γ₂) = _
    rw [range_comp, he₂]

theorem slClosedTwoIdealTriangle_eq_klein_preimage (S : SL(2, ℝ)) (p : ℍ)
    (hp : 0 < p.re) : slClosedTwoIdealTriangle S p = klein ⁻¹' slTwoIdealKleinFan S p :=
  sl_image_closedTwoIdeal_eq_klein_preimage S p hp

theorem klein_image_slClosedTwoIdealTriangle (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    klein '' slClosedTwoIdealTriangle S p = ball (0 : ℂ) 1 ∩ slTwoIdealKleinFan S p := by
  rw [slClosedTwoIdealTriangle_eq_klein_preimage S p hp]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one z, hz⟩
  · rintro ⟨hw, hf⟩
    let z := kleinHomeomorph.symm ⟨w, hw⟩
    have hz : klein z = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hw⟩)
    exact ⟨z, by simpa only [mem_preimage, hz] using hf, hz⟩

/-- The angle is now measured at the transported finite vertex S•p, using derivatives
of its actual transported geodesic boundary curves and its actual Poincare scaling. -/
theorem volume_slTwoIdealTriangle (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    volume (slTwoIdealTriangle S p) = ENNReal.ofReal (Real.pi - slTwoIdealInteriorAngle S p) := by
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ S) • zeroInfinityTriangle p) = _
  rw [measure_smul, slTwoIdealInteriorAngle_eq S p hp]
  exact volume_zeroInfinityTriangle p hp

theorem volume_slClosedTwoIdealTriangle (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    volume (slClosedTwoIdealTriangle S p) =
      ENNReal.ofReal (Real.pi - slTwoIdealInteriorAngle S p) := by
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ S) • closedZeroInfinityTriangle p) = _
  rw [measure_smul, slTwoIdealInteriorAngle_eq S p hp]
  exact volume_closedZeroInfinityTriangle p hp

theorem volume_slTwoIdealKleinFan (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    volume (klein ⁻¹' slTwoIdealKleinFan S p) =
      ENNReal.ofReal (Real.pi - slTwoIdealInteriorAngle S p) := by
  rw [← slClosedTwoIdealTriangle_eq_klein_preimage S p hp]
  exact volume_slClosedTwoIdealTriangle S p hp

theorem slTwoIdealInteriorAngle_mem (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    slTwoIdealInteriorAngle S p ∈ Ioo 0 Real.pi := by
  rw [slTwoIdealInteriorAngle_eq S p hp]
  exact zeroInfinityInteriorAngle_mem p hp

theorem slTwoIdealTriangle_real_area (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    (volume (klein ⁻¹' slTwoIdealKleinFan S p)).toReal =
      Real.pi - slTwoIdealInteriorAngle S p := by
  rw [volume_slTwoIdealKleinFan S p hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (slTwoIdealInteriorAngle_mem S p hp).2.le)]

end WP.Geometry.HyperbolicGaussBonnet
