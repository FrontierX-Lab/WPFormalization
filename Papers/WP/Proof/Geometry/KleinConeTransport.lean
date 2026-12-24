import Papers.WP.Proof.Geometry.KleinChartDifferential

noncomputable section
open scoped Pointwise Topology
open Set Metric
open WP.Geometry.CircularSectors

namespace WP.Geometry.CornerCones

theorem positive_smul_mem_cone_iff (a b x : ℂ) (r : ℝ) (hr : 0 < r) :
    r • x ∈ positiveCone a b ↔ x ∈ positiveCone a b := by
  constructor
  · rintro ⟨s, t, hs, ht, he⟩
    refine ⟨s / r, t / r, div_nonneg hs hr.le, div_nonneg ht hr.le, ?_⟩
    have hh := congrArg (fun z : ℂ => r⁻¹ • z) he
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, smul_add, smul_smul, smul_smul] at hh
    simpa only [div_eq_mul_inv, mul_comm] using hh
  · rintro ⟨s, t, hs, ht, he⟩
    exact ⟨r * s, r * t, mul_nonneg hr.le hs, mul_nonneg hr.le ht,
      by rw [he, smul_add, smul_smul, smul_smul]⟩

theorem positiveCone_positive_generators (a b : ℂ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    positiveCone (r • a) (s • b) = positiveCone a b := by
  ext x
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    exact ⟨u * r, v * s, mul_nonneg hu hr.le, mul_nonneg hv hs.le,
      by simpa only [smul_smul] using he⟩
  · rintro ⟨u, v, hu, hv, he⟩
    refine ⟨u / r, v / s, div_nonneg hu hr.le, div_nonneg hv hs.le, ?_⟩
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hs.ne']
    exact he

theorem mem_positiveCone_linear_iff (L : ℂ →L[ℝ] ℂ) (hL : Function.Injective L)
    (a b x : ℂ) : L x ∈ positiveCone (L a) (L b) ↔ x ∈ positiveCone a b := by
  constructor
  · rintro ⟨s, t, hs, ht, he⟩
    refine ⟨s, t, hs, ht, hL ?_⟩
    rw [map_add, map_smul, map_smul]
    exact he
  · rintro ⟨s, t, hs, ht, he⟩
    refine ⟨s, t, hs, ht, ?_⟩
    rw [he, map_add, map_smul, map_smul]

/-- Positive homotheties preserve the genuine open interior of the same real cone. -/
theorem positive_smul_mem_cone_interior (a b x : ℂ) (r : ℝ) (hr : 0 < r)
    (hx : x ∈ interior (positiveCone a b)) : r • x ∈ interior (positiveCone a b) := by
  have ho : IsOpen (r • interior (positiveCone a b)) :=
    (isOpenMap_smul₀ hr.ne') _ isOpen_interior
  have hsub : r • interior (positiveCone a b) ⊆ positiveCone a b := by
    rintro _ ⟨y, hy, rfl⟩
    exact (positive_smul_mem_cone_iff a b y r hr).mpr (interior_subset hy)
  exact interior_maximal hsub ho ⟨x, hx, rfl⟩

end WP.Geometry.CornerCones

namespace WP.Geometry.HyperbolicGaussBonnet

open WP.Geometry.CornerCones

/-- Actual projective chord differences identify the exact cone relation in one chart.
All endpoints may be ideal, but the genuine basepoint is finite. -/
theorem kleinAction_cone_iff (g : GL (Fin 2) ℝ) (c a b x : ℂ)
    (hc : ‖c‖ < 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    kleinAction g x - kleinAction g c ∈ positiveCone
      (kleinAction g a - kleinAction g c) (kleinAction g b - kleinAction g c) ↔
      x - c ∈ positiveCone (a - c) (b - c) := by
  have he := mem_positiveCone_linear_iff (kleinChartDerivative g c)
    (kleinChartDerivative_injective g c hc) (a - c) (b - c) (x - c)
  rw [kleinChartDerivative_chord g c x hc.le hx,
    kleinChartDerivative_chord g c a hc.le ha, kleinChartDerivative_chord g c b hc.le hb] at he
  rw [positiveCone_positive_generators _ _ _ _
    (div_pos (kleinActionDenom_pos_closed g a ha) (kleinActionDenom_pos_closed g c hc.le))
    (div_pos (kleinActionDenom_pos_closed g b hb) (kleinActionDenom_pos_closed g c hc.le))] at he
  rw [positive_smul_mem_cone_iff _ _ _ _
    (div_pos (kleinActionDenom_pos_closed g x hx) (kleinActionDenom_pos_closed g c hc.le))] at he
  exact he

end WP.Geometry.HyperbolicGaussBonnet
